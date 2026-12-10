import Mathlib

private def avoidsDistinctSums (s : ℕ → ℕ) (n z : ℕ) : Prop :=
  ¬ ∃ i j : ℕ, i < j ∧ j ≤ n + 1 ∧ s i + s j = z

private def strictGreedyTwoSumfree (f g : ℕ) (s : ℕ → ℕ) : Prop :=
  s 0 = f ∧ s 1 = g ∧ (∀ n, s n < s (n + 1)) ∧
    ∀ n, avoidsDistinctSums s n (s (n + 2)) ∧
      ∀ z, s (n + 1) < z → avoidsDistinctSums s n z → s (n + 2) ≤ z

private def firstDifference (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  s (n + 1) - s n

private def gapPeriodicFrom (s : ℕ → ℕ) (start period : ℕ) : Prop :=
  ∀ n, start ≤ n → firstDifference s n = firstDifference s (n + period)

private def hasGapPreperiod (s : ℕ → ℕ) (k : ℕ) : Prop :=
  (∃ p, 0 < p ∧ gapPeriodicFrom s k p) ∧
    ∀ j, j < k → ¬ ∃ p, 0 < p ∧ gapPeriodicFrom s j p

-- Definition 8 for f ≥ 5. The polynomials and corrections use exact rationals.
private def definition8Large (f d r h : ℕ) : ℚ :=
  let seed : ℚ := f
  let residue : ℚ := r
  let quotient : ℚ := h
  let s : ℚ := residue - ((f + (f + 1) / 2 : ℕ) : ℚ)
  let base :=
    if r = 1 then (2 * seed + 1) * quotient + (2 * seed + 7)
    else if r = 2 then (2 * seed) * quotient + (2 * seed + 7)
    else if r < f then (seed + 1) * quotient + (3 * seed + 1 + residue)
    else if r = f then (4 * seed + 1) * quotient + (5 * seed - 3)
    else if r = f + 1 then (2 * seed + 3) * quotient + (2 * seed + 7)
    else if r = 2 * f - 1 then seed * quotient + (2 * seed + 1)
    else if r = 2 * f then seed * quotient + (seed + 2)
    else if r = f + 2 then
      (4 * seed + 9) * quotient ^ 2 + (4 * seed + 9) * quotient -
        (if d % (4 * f) = f + 2 then 0 else 1)
    else if f % 2 = 0 then
      if s = 0 then
        (9 * seed + 14) / 4 * quotient ^ 2 + (15 * seed + 42) / 4 * quotient +
          (3 * seed + 2) / 2
      else if 0 < s then
        (9 * seed + 16 - 2 * s) / 4 * quotient ^ 2 +
          (15 * seed + 40 + 10 * s) / 4 * quotient + (3 * seed + 2 * s) / 2
      else
        (9 * seed + 16 + 2 * s) / 4 * quotient ^ 2 +
          (15 * seed + 42 + 6 * s) / 4 * quotient + (3 * seed + 2 + 2 * s) / 2
    else
      if s = 0 then
        (9 * seed + 15) / 4 * quotient ^ 2 + (15 * seed + 45) / 4 * quotient +
          (3 * seed - 1) / 2
      else if 0 < s then
        (9 * seed + 15 - 2 * s) / 4 * quotient ^ 2 +
          (15 * seed + 45 + 10 * s) / 4 * quotient + (3 * seed + 1 + 2 * s) / 2
      else
        (9 * seed + 15 + 2 * s) / 4 * quotient ^ 2 +
          (15 * seed + 45 + 6 * s) / 4 * quotient + (3 * seed + 3 + 2 * s) / 2
  let initialCorrection : ℚ :=
    match h with
    | 0 => -(2 * seed + residue)
    | 1 => -(3 * seed + residue)
    | _ => 0
  let extraCorrection : ℚ :=
    match r, h with
    | 1, 0 => seed - 5
    | 1, 1 => -5
    | 1, 2 => -(4 * seed + 7)
    | 2, 0 => seed - 4
    | 2, 1 => -3
    | 3, 2 => 4 * seed + 1
    | _, _ => 0
  base + initialCorrection + extraCorrection

-- Definition 8 for 1 ≤ f ≤ 4, with specific entries preceding their general row.
private def definition8Small (f r h : ℕ) : ℚ :=
  let quotient : ℚ := h
  match f, r, h with
  | 1, 1, 0 => 2
  | 1, 1, 1 => 4
  | 1, 1, 2 => 5
  | 1, 1, _ => quotient + 4
  | 1, 2, 0 => 0
  | 1, 2, _ => 1
  | 2, 1, 0 => 3
  | 2, 1, 1 => 4
  | 2, 1, 2 => 6
  | 2, 1, _ => 5 * quotient + 11
  | 2, 2, 0 => 2
  | 2, 2, 1 => 5
  | 2, 2, 2 => 7
  | 2, 2, _ => 5 * quotient + 11
  | 2, 3, _ => 2 * quotient + 5
  | 2, 4, _ => 2 * quotient + 6
  | 3, 1, 0 => 4
  | 3, 1, 1 => 5
  | 3, 1, 2 => 8
  | 3, 1, _ => 7 * quotient + 13
  | 3, 2, 0 => 4
  | 3, 2, 1 => 5
  | 3, 2, _ => 6 * quotient + 13
  | 3, 3, 0 => 4
  | 3, 3, 1 => 19
  | 3, 3, 2 => 36
  | 3, 3, 3 => 81
  | 3, 3, _ => 10 * quotient + 19
  | 3, 4, 0 => 4
  | 3, 4, _ => 9 * quotient + 14
  | 3, 5, 0 => 9
  | 3, 5, 1 => 26
  | 3, 5, _ => 21 / 2 * quotient ^ 2 + 27 / 2 * quotient
  | 3, 6, _ => 3 * quotient + 5
  | 4, 1, 0 => 5
  | 4, 1, 1 => 6
  | 4, 1, 2 => 10
  | 4, 1, _ => 9 * quotient + 15
  | 4, 2, 0 => 5
  | 4, 2, 1 => 6
  | 4, 2, _ => 8 * quotient + 15
  | 4, 3, 0 => 5
  | 4, 3, 1 => 6
  | 4, 3, 2 => 43
  | 4, 3, _ => 5 * quotient + 16
  | 4, 4, 0 => 5
  | 4, 4, 1 => 12
  | 4, 4, 2 => 116
  | 4, 4, 3 => 112
  | 4, 4, 4 => 193
  | 4, 4, _ => 32 * quotient + 40
  | 4, 5, 0 => 5
  | 4, 5, 1 => 13
  | 4, 5, _ => 11 * quotient + 15
  | 4, 6, 0 => 5
  | 4, 6, 1 => 14
  | 4, 6, 2 => 20
  | 4, 6, 3 => 51
  | 4, 6, _ =>
    if h % 2 = 0 then 25 / 4 * quotient ^ 2 - 7
    else 25 / 4 * quotient ^ 2 - 29 / 4
  | 4, 7, 0 => 11
  | 4, 7, _ => 4 * quotient + 9
  | 4, 8, _ => 4 * quotient + 6
  | _, _, _ => 0

def vanBerkelBosmaDefinition8 (f d : ℕ) : ℚ :=
  let r := (d - 1) % (2 * f) + 1
  let h := (d - 1) / (2 * f)
  if 5 ≤ f then definition8Large f d r h else definition8Small f r h

def wishpool_target_prop : Prop :=
  ∀ f d : ℕ, 0 < f → 0 < d →
    ∀ s : ℕ → ℕ, strictGreedyTwoSumfree f (f + d) s →
      ∃ k : ℕ, (k : ℚ) = vanBerkelBosmaDefinition8 f d ∧ hasGapPreperiod s k
