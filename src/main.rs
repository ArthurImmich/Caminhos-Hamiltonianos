// =============================================================================
// CAMINHOS EM UMA GRADE
// =============================================================================
//
// Problema: contar todos os caminhos Hamiltonianos numa grade N×M.
//
// Um caminho Hamiltoniano aqui é uma rota que:
//   • começa em (0, 0)
//   • termina num alvo fixado
//   • passa por TODAS os quadrados exatamente uma vez
//   • respeita uma sequência de restrições de direção:
//       'U' sobe   'D' desce   'L' vai à esquerda   'R' vai à direita
//       '?' qualquer direção
//
// Estratégia geral: backtracking com quatro podas.
//
//   Poda 1 — Alcançabilidade por DP:
//     Antes de iniciar a busca, pré-computamos para cada quadrado e passo se
//     ainda é possível chegar ao alvo no número exato de passos restantes.
//     A propagação é feita de trás para frente, passo a passo, sobre a grade.
//
//   Poda 2 — Beco-sem-saída:
//     Se um vizinho livre não tem saídas além de voltar para cá, entrar nele
//     tornaria o caminho Hamiltoniano impossível.
//
//   Poda 3 — Movimento forçado:
//     Se um vizinho livre tem exatamente uma saída, a direção de entrada nele
//     já está determinada. Se dois vizinhos exigirem direções incompatíveis,
//     é impossível continuar.
//
//   Poda 4 — Divisão da grade:
//     Se os únicos vizinhos livres estão todos num único eixo (só esq+dir
//     ou só cima+baixo), este quadrado "corta" a grade em regiões isoladas
//     tornando impossível percorrer todos quadrados.
// =============================================================================

use std::time::Instant;

// ---------------------------------------------------------------------------
// Direção de movimento
// ---------------------------------------------------------------------------
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Direction {
    Up,
    Down,
    Left,
    Right,
    Any,
}

impl Direction {
    fn parse(s: &str) -> Vec<Self> {
        s.chars()
            .map(|c| match c {
                'U' | 'u' => Direction::Up,
                'D' | 'd' => Direction::Down,
                'L' | 'l' => Direction::Left,
                'R' | 'r' => Direction::Right,
                _ => Direction::Any,
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Grade — topologia e navegação
//
// Cada quadrado ("square") é identificado pelo seu índice linear: row * cols + col.
// ---------------------------------------------------------------------------
struct Grid {
    rows: usize,
    cols: usize,
}

impl Grid {
    fn new(rows: usize, cols: usize) -> Self {
        Self { rows, cols }
    }

    fn square_count(&self) -> usize {
        self.rows * self.cols
    }

    /// Retorna o índice linear do quadrado em (row, col).
    fn square_at(&self, row: usize, col: usize) -> usize {
        row * self.cols + col
    }

    /// Converte o índice linear de volta para (row, col).
    fn position_of(&self, square: usize) -> (usize, usize) {
        (square / self.cols, square % self.cols)
    }

    /// Retorna todos os vizinhos válidos de `square`, com a direção de cada um.
    fn neighbors_of(&self, square: usize) -> Vec<(usize, Direction)> {
        let (row, col) = self.position_of(square);
        let mut neighbors = Vec::with_capacity(4);
        if row > 0 {
            neighbors.push((self.square_at(row - 1, col), Direction::Up));
        }
        if row + 1 < self.rows {
            neighbors.push((self.square_at(row + 1, col), Direction::Down));
        }
        if col > 0 {
            neighbors.push((self.square_at(row, col - 1), Direction::Left));
        }
        if col + 1 < self.cols {
            neighbors.push((self.square_at(row, col + 1), Direction::Right));
        }
        neighbors
    }
}

// ---------------------------------------------------------------------------
// Poda 1: Viabilidade Temporal (DP)
//
// O array `can_reach[square][step]` indica se é teoricamente possível 
// atingir o alvo a partir do quadrado atual exatamente no limite de passos.
//
// Cálculo (de trás para a frente):
// • Passo final: Apenas o quadrado de destino é válido.
// • Passos anteriores: Válido se possuir um vizinho válido no passo seguinte.
//
// Como ignora quadrados já visitados, serve exclusivamente para abortar (podar) caminhos 
// que são matematicamente impossíveis devido à falta de tempo/passos.
// ---------------------------------------------------------------------------
fn build_reachability(grid: &Grid, target: usize, directions: &[Direction]) -> Vec<Vec<bool>> {
    let total = directions.len();
    let mut can_reach = vec![vec![false; total + 1]; grid.square_count()];
    can_reach[target][total] = true;

    for step in (0..total).rev() {
        let required = directions[step];
        for square in 0..grid.square_count() {
            can_reach[square][step] =
                grid.neighbors_of(square)
                    .into_iter()
                    .any(|(neighbor, dir)| {
                        (required == Direction::Any || required == dir)
                            && can_reach[neighbor][step + 1]
                    });
        }
    }

    can_reach
}

// ---------------------------------------------------------------------------
// Busca — Backtracking com podas
// ---------------------------------------------------------------------------
fn count_paths(
    grid: &Grid,
    target: usize,
    can_reach: &[Vec<bool>],
    pos: usize,
    step: usize,
    directions: &[Direction],
    visited: &mut Vec<bool>,
    calls: &mut u64,
) -> u64 {
    *calls += 1;
    let total = directions.len();
    let remaining = total - step;

    // Poda 1: alcançabilidade pré-computada
    if !can_reach[pos][step] {
        return 0;
    }

    if visited[pos] {
        return 0;
    }

    // Caso base: chegamos ao alvo no passo exato
    if pos == target {
        return (step == total) as u64;
    }

    if step == total {
        return 0;
    }

    visited[pos] = true;

    // Filtra os vizinhos ainda livres
    let free: Vec<(usize, Direction)> = grid
        .neighbors_of(pos)
        .into_iter()
        .filter(|(sq, _)| !visited[*sq])
        .collect();

    let has_free_up = free.iter().any(|(_, d)| *d == Direction::Up);
    let has_free_down = free.iter().any(|(_, d)| *d == Direction::Down);
    let has_free_left = free.iter().any(|(_, d)| *d == Direction::Left);
    let has_free_right = free.iter().any(|(_, d)| *d == Direction::Right);

    // Poda 4: divisão da grade
    // Vizinhos livres somente no eixo horizontal OU somente no eixo vertical
    // → este quadrado separa a grade em regiões desconexas.
    //  [V] [V] [V] [ ]
    //  [ ] [ ] [X] [ ]
    //  [ ] [ ] [V] [ ]
    //  [ ] [ ] [V] [ ]
    let splits_grid = (!has_free_up && !has_free_down && has_free_left && has_free_right)
        || (has_free_up && has_free_down && !has_free_left && !has_free_right);

    if splits_grid {
        visited[pos] = false;
        return 0;
    }

    // Podas 2 e 3: analisa as saídas de cada vizinho livre
    let mut forced_dir: Option<Direction> = None;
    let mut is_dead_end = false;

    for &(next_sq, dir) in &free {
        // Conta as saídas de `next_sq` (não conta `pos`, que já está marcado)
        let exits = grid
            .neighbors_of(next_sq)
            .into_iter()
            .filter(|(sq, _)| !visited[*sq])
            .count();

        if exits == 0 {
            // Poda 2: beco-sem-saída.
            // Única exceção: o alvo no último passo não precisa de saída.
            //  [V] [V] [V] [ ]
            //  [V] [A] [X] [ ]
            //  [V] [V] [ ] [ ]
            //  [ ] [ ] [ ] [ ]
            if !(next_sq == target && remaining == 1) {
                is_dead_end = true;
                break;
            }
        } else if exits == 1 && next_sq != target {
            // Poda 3: movimento forçado.
            // `next_sq` tem exatamente uma saída além de nós → só pode ser
            // alcançado vindo de `pos`, então esta direção fica forçada.
            // Se dois vizinhos distintos impõem forçamentos, é impossível.
            //  [V] [V] [V] [V]
            //  [V] [A] [X] [B]
            //  [V] [Y] [ ] [Z]
            //  [ ] [ ] [ ] [V]
            match forced_dir {
                Some(_) => {
                    is_dead_end = true;
                    break;
                }
                None => {
                    forced_dir = Some(dir);
                }
            }
        }
    }

    if is_dead_end {
        visited[pos] = false;
        return 0;
    }

    // Recursão nos movimentos permitidos
    let required = directions[step];
    let mut total_paths = 0u64;

    for &(next_sq, dir) in &free {
        let direction_ok = required == Direction::Any || required == dir;
        let forced_ok = forced_dir.map_or(true, |f| f == dir);

        if direction_ok && forced_ok {
            total_paths += count_paths(
                grid,
                target,
                can_reach,
                next_sq,
                step + 1,
                directions,
                visited,
                calls,
            );
        }
    }

    visited[pos] = false;
    total_paths
}

// ---------------------------------------------------------------------------
// Programa principal
// ---------------------------------------------------------------------------
fn main() {
    let timer = Instant::now();

    let steps = "????????????????????????????????????????????????";
    // let steps = "??????R??????U??????????????????????????LD????D?";
    let directions = Direction::parse(steps);

    let (rows, cols) = (7, 7);
    let start = (0, 0); // (linha, coluna)
    let target = (rows - 1, 0); // canto inferior esquerdo

    let grid = Grid::new(rows, cols);
    let start_sq = grid.square_at(start.0, start.1);
    let target_sq = grid.square_at(target.0, target.1);

    let can_reach = build_reachability(&grid, target_sq, &directions);

    let mut visited = vec![false; grid.square_count()];
    let mut calls = 0u64;

    let result = count_paths(
        &grid,
        target_sq,
        &can_reach,
        start_sq,
        0,
        &directions,
        &mut visited,
        &mut calls,
    );

    println!("Tempo: {:.4} s", timer.elapsed().as_secs_f64());
    println!("Chamadas recursivas: {}", calls);
    println!("Caminhos encontrados: {}", result);
}
