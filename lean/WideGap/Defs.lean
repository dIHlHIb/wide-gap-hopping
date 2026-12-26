import Std

/-!
# The objects of the paper

A word is a function `x : Nat → Nat`. Only its values `x 0, ..., x (n-1)` are used, and indices are
read cyclically modulo the period `n = k * s`. No proof is needed to read this file.
-/

namespace WideGap

/-- Ordinary distance `|a - b|` of two natural numbers. -/
def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- How often the symbol `a` occurs among `x 0, ..., x (n-1)`. -/
def occ (x : Nat → Nat) (n a : Nat) : Nat :=
  ((List.range n).filter (fun i => x i == a)).length

/-- `H(u)`: the number of `i < n` with `x (i+u) = x i`, the index `i+u` read modulo `n`. -/
def hits (x : Nat → Nat) (n u : Nat) : Nat :=
  ((List.range n).filter (fun i => x ((i + u) % n) == x i)).length

/-- The size of the cyclic step from position `i` to the next one. -/
def step (x : Nat → Nat) (n i : Nat) : Nat := dist (x ((i + 1) % n)) (x i)

/-- The least size of the `n` cyclic steps. -/
def minStep (x : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun m i => min m (step x n i)) (step x n 0)

/-- The gap `e`: the least step size minus one, an integer (it is `-1` if two neighbours agree). -/
def gap (x : Nat → Nat) (n : Nat) : Int := (minStep x n : Int) - 1

/-- A uniform word over `0, ..., s-1` in which each symbol occurs `k` times, with at most `k`
coincidences at every shift that is not a multiple of the period. -/
structure OptimalUniform (k s : Nat) (x : Nat → Nat) : Prop where
  range : ∀ i, i < k * s → x i < s
  uniform : ∀ a, a < s → occ x (k * s) a = k
  peak : ∀ u, 0 < u → u < k * s → hits x (k * s) u ≤ k

end WideGap
