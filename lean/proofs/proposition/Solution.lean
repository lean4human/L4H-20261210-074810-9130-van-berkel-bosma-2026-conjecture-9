-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.Sumfree.StrictTwoSumfreePreperiodRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S1.Words.Sumfree.StrictTwoSumfreePreperiodRefutation.result
  intro s hs
  obtain ⟨k, hk, hpre⟩ := h 5 16 (by decide) (by decide) s hs
  have hformula : vanBerkelBosmaDefinition8 5 16 = (9 : ℚ) := by decide
  rw [hformula] at hk
  have hk9 : k = 9 := by exact_mod_cast hk
  subst k
  exact hpre
