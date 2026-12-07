import Influence.Defs

open Finset BigOperators

namespace Influence.Captured

open Influence

theorem captured (hR : Influence.StmtRestrict) (hS : Influence.StmtSymm)
    (hC : Influence.StmtCount) (hK : Influence.StmtCapture) : Influence.StmtCaptured := by
  intro n r m hr hm hmn p hp0 hp1 f hf hhyp
  have hmR : (4:ℝ) ≤ (m:ℝ) := by
    have : 4 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0:ℝ) < (m:ℝ) := by linarith
  have hnpos : (0:ℝ) < (n:ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hsig : 0 < sig p := Real.sqrt_pos.mpr (mul_pos hp0 (by linarith))
  have hlog : 0 < Real.log (m:ℝ) := Real.log_pos (by linarith)
  have hk : 0 < sig p * Real.log (m:ℝ) / 64 := by positivity
  have hNpos : (0:ℝ) < ((blocks n m).card : ℝ) := by
    have : 0 < (blocks n m).card := by
      unfold blocks
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hmn
    exact_mod_cast this
  have hI : ∀ e : Edge n r, 0 ≤ influence p f e := by
    intro e
    unfold influence expect
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg
    · unfold weight
      apply Finset.prod_nonneg
      intro i _
      split_ifs <;> linarith
    · show 0 ≤ (if f (Function.update x e true) ≠ f (Function.update x e false) then (1:ℝ) else 0)
      split_ifs <;> norm_num
  have hc : ∀ S : Finset (Edge n r), 0 ≤ coef p (val f) S ^ 2 := fun S => sq_nonneg _
  -- the estimate for one block
  have hblock : ∀ B ∈ blocks n m,
      ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
          (fun S => 1 ≤ (S ∩ freeEdges B).card ∧
            ((S ∩ freeEdges B).card : ℝ) ≤ sig p * Real.log m / 64),
        coef p (val f) S ^ 2
      ≤ (m:ℝ) ^ (-(1 / 4) : ℝ) * ∑ e ∈ (freeEdges B : Finset (Edge n r)), influence p f e := by
    intro B hB
    have hBc : B.card = m := (Finset.mem_powersetCard.mp hB).2
    exact hR (Edge n r) p hp0 hp1 (m:ℝ) (by linarith) f (freeEdges B)
      (fun y i => hS n r m (by omega) (by omega) p hp0 hp1 f hf B hBc y i)
  have hsum := Finset.sum_le_sum hblock
  -- left side
  have hL : ∀ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
        (fun S => 1 ≤ S.card ∧
          (S.card : ℝ) ≤ (sig p * Real.log m / 64 / r) ^ ((r : ℝ) / (r - 1))),
      (m : ℝ) / (2 * n) * (blocks n m).card * coef p (val f) S ^ 2
        ≤ ∑ B ∈ blocks n m, if (1 ≤ (S ∩ freeEdges B).card ∧
            ((S ∩ freeEdges B).card : ℝ) ≤ sig p * Real.log m / 64)
            then coef p (val f) S ^ 2 else 0 := by
    intro S hS'
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hS').2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (hK n r m hr (by omega) (by omega) hmn _ hk hhyp S h1 h2) (hc S)
  have hleft : ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
        (fun S => 1 ≤ S.card ∧
          (S.card : ℝ) ≤ (sig p * Real.log m / 64 / r) ^ ((r : ℝ) / (r - 1))),
      (m : ℝ) / (2 * n) * (blocks n m).card * coef p (val f) S ^ 2
      ≤ ∑ B ∈ blocks n m, ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
          (fun S => 1 ≤ (S ∩ freeEdges B).card ∧
            ((S ∩ freeEdges B).card : ℝ) ≤ sig p * Real.log m / 64),
        coef p (val f) S ^ 2 := by
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
              (fun S => 1 ≤ S.card ∧
                (S.card : ℝ) ≤ (sig p * Real.log m / 64 / r) ^ ((r : ℝ) / (r - 1))),
            ∑ B ∈ blocks n m, if (1 ≤ (S ∩ freeEdges B).card ∧
              ((S ∩ freeEdges B).card : ℝ) ≤ sig p * Real.log m / 64)
              then coef p (val f) S ^ 2 else 0 := Finset.sum_le_sum hL
      _ ≤ ∑ S : Finset (Edge n r),
            ∑ B ∈ blocks n m, if (1 ≤ (S ∩ freeEdges B).card ∧
              ((S ∩ freeEdges B).card : ℝ) ≤ sig p * Real.log m / 64)
              then coef p (val f) S ^ 2 else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro S _ _
          apply Finset.sum_nonneg
          intro B _
          split_ifs
          · exact hc S
          · exact le_rfl
      _ = ∑ B ∈ blocks n m, ∑ S : Finset (Edge n r),
            if (1 ≤ (S ∩ freeEdges B).card ∧
              ((S ∩ freeEdges B).card : ℝ) ≤ sig p * Real.log m / 64)
              then coef p (val f) S ^ 2 else 0 := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro B _
          rw [Finset.sum_filter]
  -- right side
  have hright : ∑ B ∈ blocks n m, (m:ℝ) ^ (-(1 / 4) : ℝ) *
        ∑ e ∈ (freeEdges B : Finset (Edge n r)), influence p f e
      ≤ (m:ℝ) ^ (-(1 / 4) : ℝ) *
        ((r : ℝ) * m / n * (blocks n m).card * totalInfluence p f) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ B ∈ blocks n m, ∑ e ∈ (freeEdges B : Finset (Edge n r)), influence p f e
        = ∑ B ∈ blocks n m, ∑ e : Edge n r,
            if e ∈ (freeEdges B : Finset (Edge n r)) then influence p f e else 0 := by
          apply Finset.sum_congr rfl
          intro B _
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ e : Edge n r, ∑ B ∈ blocks n m,
            if e ∈ (freeEdges B : Finset (Edge n r)) then influence p f e else 0 :=
          Finset.sum_comm
      _ ≤ ∑ e : Edge n r, (r : ℝ) * m / n * (blocks n m).card * influence p f e := by
          apply Finset.sum_le_sum
          intro e _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hC n r m (by omega) hmn e) (hI e)
      _ = (r : ℝ) * m / n * (blocks n m).card * totalInfluence p f := by
          unfold totalInfluence
          rw [Finset.mul_sum]
  have hfin := (hleft.trans hsum).trans hright
  rw [← Finset.mul_sum] at hfin
  have hpos : (0:ℝ) < (m : ℝ) / (2 * n) * (blocks n m).card :=
    mul_pos (div_pos hmpos (by linarith)) hNpos
  refine le_of_mul_le_mul_left ?_ hpos
  calc _ ≤ _ := hfin
    _ = _ := by
      have hn0 : (n:ℝ) ≠ 0 := hnpos.ne'
      field_simp
      try ring

end Influence.Captured

#print axioms Influence.Captured.captured
