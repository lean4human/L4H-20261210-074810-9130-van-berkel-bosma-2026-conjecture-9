-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.Sumfree.StrictTwoSumfreePreperiodRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S1.Words.Sumfree.StrictTwoSumfreePreperiodRefutation.result
  intro s hs
  obtain ⟨k, hk, hpre⟩ := h 5 16 (by decide) (by decide) s hs
  have hformula : vanBerkelBosmaDefinition8 5 16 = (9 : ℚ) := by
    -- Here 16 = 6 + (2 * 5) * 1, so Definition 8(e) and (k1) apply.
    let seed : ℚ := (5 : ℕ)
    let residue : ℚ := (6 : ℕ)
    let quotient : ℚ := (1 : ℕ)
    with_unfolding_all
      change (2 * seed + 3) * quotient + (2 * seed + 7) +
        (-(3 * seed + residue)) + 0 = (9 : ℚ)
    norm_num [seed, residue, quotient]
  rw [hformula] at hk
  have hk9 : k = 9 := by exact_mod_cast hk
  subst k
  exact hpre
