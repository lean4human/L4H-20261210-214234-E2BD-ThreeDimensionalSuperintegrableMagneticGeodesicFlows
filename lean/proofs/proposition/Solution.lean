import Target

private abbrev PosE2BD := Fin 3 → ℝ
private abbrev PhaseE2BD := PosE2BD × PosE2BD

private def projPosE2BD (i : Fin 3) : PosE2BD →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

private def projXE2BD (i : Fin 3) : PhaseE2BD →L[ℝ] ℝ :=
  (projPosE2BD i).comp (ContinuousLinearMap.fst ℝ PosE2BD PosE2BD)

private def projPE2BD (i : Fin 3) : PhaseE2BD →L[ℝ] ℝ :=
  (projPosE2BD i).comp (ContinuousLinearMap.snd ℝ PosE2BD PosE2BD)

private def GE2BD : PosE2BD → Fin 3 → Fin 3 → ℝ :=
  fun _ i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0

private def AE2BD : PosE2BD → Fin 3 → ℝ :=
  fun x i => if i = 2 then x 0 else 0

private noncomputable def HE2BD (z : PhaseE2BD) : ℝ :=
  z.2 0 * z.2 1 + (1 / 2 : ℝ) * (z.2 2 + z.1 0) ^ 2

private noncomputable def FE2BD : Fin 5 → PhaseE2BD → ℝ
  | 0 => fun z => z.2 1
  | 1 => fun z => z.2 2
  | 2 => fun z => z.2 0 + z.1 2
  | 3 => fun z => z.2 0 * z.2 1 + (1 / 2 : ℝ) * (z.2 2 + z.1 0) ^ 2
  | 4 => fun z =>
      6 * z.2 1 ^ 2 * z.1 1 - 6 * z.2 0 * z.2 1 * z.1 0 -
        3 * z.2 2 * z.1 0 ^ 2 - 2 * z.1 0 ^ 3

private def alpha000 : Fin 3 → ℕ := ![0, 0, 0]
private def alpha100 : Fin 3 → ℕ := ![1, 0, 0]
private def alpha010 : Fin 3 → ℕ := ![0, 1, 0]
private def alpha001 : Fin 3 → ℕ := ![0, 0, 1]
private def alpha110 : Fin 3 → ℕ := ![1, 1, 0]
private def alpha002 : Fin 3 → ℕ := ![0, 0, 2]
private def alpha020 : Fin 3 → ℕ := ![0, 2, 0]

private def SE2BD : Fin 5 → Finset (Fin 3 → ℕ)
  | 0 => {alpha010}
  | 1 => {alpha001}
  | 2 => {alpha100, alpha000}
  | 3 => {alpha110, alpha002, alpha001, alpha000}
  | 4 => {alpha020, alpha110, alpha001, alpha000}

private noncomputable def aE2BD : Fin 5 → (Fin 3 → ℕ) → PosE2BD → ℝ
  | 0 => fun _ _ => 1
  | 1 => fun _ _ => 1
  | 2 => fun α x => if α = alpha100 then 1 else x 2
  | 3 => fun α x =>
      if α = alpha110 then 1
      else if α = alpha002 then (1 / 2 : ℝ)
      else if α = alpha001 then x 0
      else (1 / 2 : ℝ) * x 0 ^ 2
  | 4 => fun α x =>
      if α = alpha020 then 6 * x 1
      else if α = alpha110 then -6 * x 0
      else if α = alpha001 then -3 * x 0 ^ 2
      else -2 * x 0 ^ 3

private lemma hasFDerivAt_projX (i : Fin 3) (z : PhaseE2BD) :
    HasFDerivAt (fun w : PhaseE2BD => w.1 i) (projXE2BD i) z :=
  (projXE2BD i).hasFDerivAt

private lemma hasFDerivAt_projP (i : Fin 3) (z : PhaseE2BD) :
    HasFDerivAt (fun w : PhaseE2BD => w.2 i) (projPE2BD i) z :=
  (projPE2BD i).hasFDerivAt

private lemma hasFDerivAt_HE2BD (z : PhaseE2BD) :
    HasFDerivAt HE2BD
      (z.2 1 • projPE2BD 0 + z.2 0 • projPE2BD 1 +
        (z.2 2 + z.1 0) • (projPE2BD 2 + projXE2BD 0)) z := by
  have h1 : HasFDerivAt (fun w : PhaseE2BD => w.2 0 * w.2 1)
      (z.2 0 • projPE2BD 1 + z.2 1 • projPE2BD 0) z :=
    (projPE2BD 0).hasFDerivAt.mul (projPE2BD 1).hasFDerivAt
  have hsum : HasFDerivAt (fun w : PhaseE2BD => w.2 2 + w.1 0) (projPE2BD 2 + projXE2BD 0) z :=
    (projPE2BD 2).hasFDerivAt.add (projXE2BD 0).hasFDerivAt
  have h2 := (hsum.pow 2).const_mul (1 / 2 : ℝ)
  have h := h1.add h2
  have hfun : ((fun w : PhaseE2BD => w.2 0 * w.2 1) +
      fun y : PhaseE2BD => 1 / 2 * (y.2 2 + y.1 0) ^ 2) = HE2BD := by
    ext v; simp [HE2BD]
  have hder : (z.2 0 • projPE2BD 1 + z.2 1 • projPE2BD 0 +
      (1 / 2 : ℝ) • ((2 : ℕ) • (z.2 2 + z.1 0) ^ (2 - 1)) • (projPE2BD 2 + projXE2BD 0)) =
      (z.2 1 • projPE2BD 0 + z.2 0 • projPE2BD 1 +
        (z.2 2 + z.1 0) • (projPE2BD 2 + projXE2BD 0)) := by
    exact ContinuousLinearMap.ext fun v => by simp [projPE2BD, projXE2BD]; ring
  rw [hfun, hder] at h
  exact h

private lemma hasFDerivAt_FE2BD_0 (z : PhaseE2BD) :
    HasFDerivAt (FE2BD 0) (projPE2BD 1) z :=
  hasFDerivAt_projP 1 z

private lemma hasFDerivAt_FE2BD_1 (z : PhaseE2BD) :
    HasFDerivAt (FE2BD 1) (projPE2BD 2) z :=
  hasFDerivAt_projP 2 z

private lemma hasFDerivAt_FE2BD_2 (z : PhaseE2BD) :
    HasFDerivAt (FE2BD 2) (projPE2BD 0 + projXE2BD 2) z :=
  (hasFDerivAt_projP 0 z).add (hasFDerivAt_projX 2 z)

private lemma hasFDerivAt_FE2BD_3 (z : PhaseE2BD) :
    HasFDerivAt (FE2BD 3)
      ((z.2 1) • projPE2BD 0 + (z.2 0) • projPE2BD 1 +
        (z.2 2 + z.1 0) • (projPE2BD 2 + projXE2BD 0)) z :=
  hasFDerivAt_HE2BD z

private lemma hasFDerivAt_FE2BD_4 (z : PhaseE2BD) :
    HasFDerivAt (FE2BD 4)
      ((-(6 * z.2 0 * z.2 1 + 6 * z.2 2 * z.1 0 + 6 * z.1 0 ^ 2)) • projXE2BD 0 +
        (6 * z.2 1 ^ 2) • projXE2BD 1 +
        (-(6 * z.2 1 * z.1 0)) • projPE2BD 0 +
        (12 * z.2 1 * z.1 1 - 6 * z.2 0 * z.1 0) • projPE2BD 1 +
        (-(3 * z.1 0 ^ 2)) • projPE2BD 2) z := by
  have hx0 : HasFDerivAt (fun w : PhaseE2BD => w.1 0) (projXE2BD 0) z := (projXE2BD 0).hasFDerivAt
  have hx1 : HasFDerivAt (fun w : PhaseE2BD => w.1 1) (projXE2BD 1) z := (projXE2BD 1).hasFDerivAt
  have hp0 : HasFDerivAt (fun w : PhaseE2BD => w.2 0) (projPE2BD 0) z := (projPE2BD 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : PhaseE2BD => w.2 1) (projPE2BD 1) z := (projPE2BD 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun w : PhaseE2BD => w.2 2) (projPE2BD 2) z := (projPE2BD 2).hasFDerivAt
  have ht1 := ((hp1.pow 2).const_mul (6 : ℝ)).mul hx1
  have ht2 := ((hp0.const_mul (6 : ℝ)).mul hp1).mul hx0
  have ht3 := (hp2.const_mul (3 : ℝ)).mul (hx0.pow 2)
  have ht4 := (hx0.pow 3).const_mul (2 : ℝ)
  have h := ((ht1.sub ht2).sub ht3).sub ht4
  have hfun : ((((fun y : PhaseE2BD => 6 * y.2 1 ^ 2) * fun w : PhaseE2BD => w.1 1) -
      ((fun y : PhaseE2BD => 6 * y.2 0) * fun w : PhaseE2BD => w.2 1) * fun w : PhaseE2BD => w.1 0) -
      (fun y : PhaseE2BD => 3 * y.2 2) * fun x : PhaseE2BD => x.1 0 ^ 2) -
      (fun y : PhaseE2BD => 2 * y.1 0 ^ 3) = FE2BD 4 := by
    ext v; simp [FE2BD]
  have hder : ((6 * z.2 1 ^ 2) • projXE2BD 1 + z.1 1 • (6 : ℝ) • ((2 : ℕ) • z.2 1 ^ (2 - 1)) • projPE2BD 1 -
      (((fun y : PhaseE2BD => 6 * y.2 0) * fun w : PhaseE2BD => w.2 1) z • projXE2BD 0 +
        z.1 0 • ((6 * z.2 0) • projPE2BD 1 + z.2 1 • (6 : ℝ) • projPE2BD 0)) -
      ((3 * z.2 2) • ((2 : ℕ) • z.1 0 ^ (2 - 1)) • projXE2BD 0 + z.1 0 ^ 2 • (3 : ℝ) • projPE2BD 2) -
      (2 : ℝ) • ((3 : ℕ) • z.1 0 ^ (3 - 1)) • projXE2BD 0) =
      ((-(6 * z.2 0 * z.2 1 + 6 * z.2 2 * z.1 0 + 6 * z.1 0 ^ 2)) • projXE2BD 0 +
        (6 * z.2 1 ^ 2) • projXE2BD 1 +
        (-(6 * z.2 1 * z.1 0)) • projPE2BD 0 +
        (12 * z.2 1 * z.1 1 - 6 * z.2 0 * z.1 0) • projPE2BD 1 +
        (-(3 * z.1 0 ^ 2)) • projPE2BD 2) :=
    ContinuousLinearMap.ext fun v => by simp [projPE2BD, projXE2BD]; ring
  rw [hfun, hder] at h
  exact h

private lemma H_eq_HE2BD (z : PhaseE2BD) :
    (1 / 2 : ℝ) * (Finset.univ.sum (fun i : Fin 3 =>
      Finset.univ.sum (fun j : Fin 3 =>
        GE2BD z.1 i j * (z.2 i + AE2BD z.1 i) * (z.2 j + AE2BD z.1 j)))) + 0 = HE2BD z := by
  simp only [Fin.sum_univ_three, GE2BD, AE2BD, HE2BD]
  norm_num
  ring

private lemma projX_e (i j : Fin 3) :
    projXE2BD i ((fun k => if k = j then (1 : ℝ) else 0), 0) = if i = j then 1 else 0 := by
  simp [projXE2BD, projPosE2BD]

private lemma projX_zero (i j : Fin 3) :
    projXE2BD i (0, (fun k => if k = j then (1 : ℝ) else 0)) = 0 := by
  simp [projXE2BD, projPosE2BD]

private lemma projP_e (i j : Fin 3) :
    projPE2BD i (0, (fun k => if k = j then (1 : ℝ) else 0)) = if i = j then 1 else 0 := by
  simp [projPE2BD, projPosE2BD]

private lemma projP_zero (i j : Fin 3) :
    projPE2BD i ((fun k => if k = j then (1 : ℝ) else 0), 0) = 0 := by
  simp [projPE2BD, projPosE2BD]

private lemma contDiff_posE2BD (i : Fin 3) : ContDiff ℝ ⊤ (fun x : PosE2BD => x i) :=
  (projPosE2BD i).contDiff

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨Set.univ, GE2BD, AE2BD, 0, FE2BD, SE2BD, aE2BD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_univ
  · intro i j
    exact contDiffOn_const
  · intro i
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (contDiff_posE2BD 0).contDiffOn
  · intro x _ i j
    fin_cases i <;> fin_cases j <;> simp [GE2BD]
  · intro x _ v hv
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    simp only [Fin.sum_univ_three, GE2BD] at h0 h1 h2
    norm_num at h0 h1 h2
    ext i
    fin_cases i
    · exact h1
    · exact h0
    · exact h2
  · refine ⟨0, Set.mem_univ _, 0, 2, ?_⟩
    dsimp only
    have hA2 : fderiv ℝ (fun y : PosE2BD => AE2BD y 2) 0 = projPosE2BD 0 := by
      have h : (fun y : PosE2BD => AE2BD y 2) = fun y => projPosE2BD 0 y := by
        ext y; simp [AE2BD, projPosE2BD]
      rw [h]
      exact (projPosE2BD 0).hasFDerivAt.fderiv
    have hA0 : fderiv ℝ (fun y : PosE2BD => AE2BD y 0) 0 = 0 := by
      have h : (fun y : PosE2BD => AE2BD y 0) = fun _ => (0 : ℝ) := by
        ext y; simp [AE2BD]
      rw [h]
      exact (hasFDerivAt_const (0 : ℝ) (0 : PosE2BD)).fderiv
    rw [hA2, hA0]
    simp [projPosE2BD]
  · intro k
    fin_cases k
    · exact (projPE2BD 1).contDiff.contDiffOn
    · exact (projPE2BD 2).contDiff.contDiffOn
    · exact ((projPE2BD 0).contDiff.add (projXE2BD 2).contDiff).contDiffOn
    · exact (((projPE2BD 0).contDiff.mul (projPE2BD 1).contDiff).add
        (contDiff_const.mul (((projPE2BD 2).contDiff.add (projXE2BD 0).contDiff).pow 2))).contDiffOn
    · exact (((((contDiff_const.mul ((projPE2BD 1).contDiff.pow 2)).mul (projXE2BD 1).contDiff).sub
        (((contDiff_const.mul (projPE2BD 0).contDiff).mul (projPE2BD 1).contDiff).mul
          (projXE2BD 0).contDiff)).sub
        ((contDiff_const.mul (projPE2BD 2).contDiff).mul ((projXE2BD 0).contDiff.pow 2))).sub
        (contDiff_const.mul ((projXE2BD 0).contDiff.pow 3))).contDiffOn
  · intro k α _
    fin_cases k
    · exact contDiffOn_const
    · exact contDiffOn_const
    · dsimp only [aE2BD]
      split_ifs
      · exact contDiffOn_const
      · exact (contDiff_posE2BD 2).contDiffOn
    · dsimp only [aE2BD]
      split_ifs
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact (contDiff_posE2BD 0).contDiffOn
      · exact (contDiff_const.mul ((contDiff_posE2BD 0).pow 2)).contDiffOn
    · dsimp only [aE2BD]
      split_ifs
      · exact (contDiff_const.mul (contDiff_posE2BD 1)).contDiffOn
      · exact (contDiff_const.mul (contDiff_posE2BD 0)).contDiffOn
      · exact (contDiff_const.mul ((contDiff_posE2BD 0).pow 2)).contDiffOn
      · exact (contDiff_const.mul ((contDiff_posE2BD 0).pow 3)).contDiffOn
  · intro k z _
    have hne : alpha100 ≠ alpha000 ∧ alpha110 ≠ alpha002 ∧ alpha110 ≠ alpha001 ∧
        alpha110 ≠ alpha000 ∧ alpha002 ≠ alpha001 ∧ alpha002 ≠ alpha000 ∧
        alpha001 ≠ alpha000 ∧ alpha020 ≠ alpha110 ∧ alpha020 ≠ alpha001 ∧
        alpha020 ≠ alpha000 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> (first
          | exact absurd (congr_fun h 0) (by decide)
          | exact absurd (congr_fun h 1) (by decide)
          | exact absurd (congr_fun h 2) (by decide))
    fin_cases k
    · simp [FE2BD, SE2BD, aE2BD, Fin.prod_univ_three, alpha010]
    · simp [FE2BD, SE2BD, aE2BD, Fin.prod_univ_three, alpha001]
    · simp [FE2BD, SE2BD, aE2BD, Fin.prod_univ_three, hne.1, alpha100, alpha000]
    · simp [FE2BD, SE2BD, aE2BD, Fin.prod_univ_three, hne.2.1, hne.2.2.1, hne.2.2.2.1,
        hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, alpha110, alpha002, alpha001, alpha000]
      ring
    · simp [FE2BD, SE2BD, aE2BD, Fin.prod_univ_three, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.2.1,
        alpha020, alpha110, alpha001, alpha000]
      ring
  · intro k z _
    have hHeq : (fun w : PhaseE2BD =>
        (1 / 2 : ℝ) * (Finset.univ.sum (fun i : Fin 3 =>
          Finset.univ.sum (fun j : Fin 3 =>
            GE2BD w.1 i j * (w.2 i + AE2BD w.1 i) * (w.2 j + AE2BD w.1 j)))) + 0) = HE2BD := by
      ext w; exact H_eq_HE2BD w
    dsimp only
    rw [hHeq]
    have hH : fderiv ℝ HE2BD z =
        (z.2 1) • projPE2BD 0 + (z.2 0) • projPE2BD 1 +
          (z.2 2 + z.1 0) • (projPE2BD 2 + projXE2BD 0) :=
      (hasFDerivAt_HE2BD z).fderiv
    fin_cases k
    · erw [(hasFDerivAt_FE2BD_0 z).fderiv, hH]
      simp [Fin.sum_univ_three, projX_e, projX_zero, projP_e, projP_zero]
    · erw [(hasFDerivAt_FE2BD_1 z).fderiv, hH]
      simp [Fin.sum_univ_three, projX_e, projX_zero, projP_e, projP_zero]
    · erw [(hasFDerivAt_FE2BD_2 z).fderiv, hH]
      simp [Fin.sum_univ_three, projX_e, projX_zero, projP_e, projP_zero]
    · erw [(hasFDerivAt_FE2BD_3 z).fderiv]
      simp [Fin.sum_univ_three, projX_e, projX_zero, projP_e, projP_zero]
      ring
    · erw [(hasFDerivAt_FE2BD_4 z).fderiv, hH]
      simp [Fin.sum_univ_three, projX_e, projX_zero, projP_e, projP_zero]
      ring
  · intro z _
    have hli : ∀ w : PhaseE2BD, w.2 1 ≠ 0 →
        LinearIndependent ℝ (fun k : Fin 5 => fderiv ℝ (FE2BD k) w) := by
      intro w hw
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hf0 := (hasFDerivAt_FE2BD_0 w).fderiv
      have hf1 := (hasFDerivAt_FE2BD_1 w).fderiv
      have hf2 := (hasFDerivAt_FE2BD_2 w).fderiv
      have hf3 := (hasFDerivAt_FE2BD_3 w).fderiv
      have hf4 := (hasFDerivAt_FE2BD_4 w).fderiv
      have heval : ∀ v : PhaseE2BD,
          g 0 * fderiv ℝ (FE2BD 0) w v + g 1 * fderiv ℝ (FE2BD 1) w v +
          g 2 * fderiv ℝ (FE2BD 2) w v + g 3 * fderiv ℝ (FE2BD 3) w v +
          g 4 * fderiv ℝ (FE2BD 4) w v = 0 := by
        intro v
        have h := congr_arg (fun L : PhaseE2BD →L[ℝ] ℝ => L v) hg
        simp only [Fin.sum_univ_five, add_apply,
          smul_apply, zero_apply, smul_eq_mul] at h
        linarith
      have h_x1 := heval ((fun k => if k = (1 : Fin 3) then (1 : ℝ) else 0), 0)
      rw [hf0, hf1, hf2, hf3, hf4] at h_x1
      simp only [add_apply, smul_apply, smul_eq_mul,
        projX_e, projP_zero] at h_x1
      norm_num at h_x1
      have hg4 : g 4 = 0 := h_x1.resolve_right hw
      have h_x2 := heval ((fun k => if k = (2 : Fin 3) then (1 : ℝ) else 0), 0)
      rw [hf0, hf1, hf2, hf3, hf4] at h_x2
      simp only [add_apply, smul_apply, smul_eq_mul,
        projX_e, projP_zero] at h_x2
      norm_num at h_x2
      have hg2 : g 2 = 0 := by linarith
      have h_p0 := heval (0, (fun k => if k = (0 : Fin 3) then (1 : ℝ) else 0))
      rw [hf0, hf1, hf2, hf3, hf4, hg2, hg4] at h_p0
      simp only [add_apply, smul_apply, smul_eq_mul,
        projX_zero, projP_e] at h_p0
      norm_num at h_p0
      have hg3 : g 3 = 0 := h_p0.resolve_right hw
      have h_p1 := heval (0, (fun k => if k = (1 : Fin 3) then (1 : ℝ) else 0))
      rw [hf0, hf1, hf2, hf3, hf4, hg2, hg3, hg4] at h_p1
      simp only [add_apply, smul_apply, smul_eq_mul,
        projX_zero, projP_e] at h_p1
      norm_num at h_p1
      have hg0 : g 0 = 0 := by linarith
      have h_p2 := heval (0, (fun k => if k = (2 : Fin 3) then (1 : ℝ) else 0))
      rw [hf0, hf1, hf2, hf3, hf4, hg0, hg2, hg3, hg4] at h_p2
      simp only [add_apply, smul_apply, smul_eq_mul,
        projX_zero, projP_e] at h_p2
      norm_num at h_p2
      have hg1 : g 1 = 0 := by linarith
      intro i
      fin_cases i <;> assumption
    by_cases hz : z.2 1 ≠ 0
    · exact subset_closure ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, hli z hz⟩
    · push_neg at hz
      let u : ℕ → PhaseE2BD := fun n =>
        (z.1, fun i => if i = 1 then (1 : ℝ) / ((n : ℝ) + 1) else z.2 i)
      have hu_mem : ∀ n : ℕ, u n ∈ {w ∈ Set.prod (Set.univ : Set PosE2BD) (Set.univ : Set PosE2BD) |
          LinearIndependent ℝ (fun k : Fin 5 => fderiv ℝ (FE2BD k) w)} := by
        intro n
        refine ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, hli (u n) ?_⟩
        dsimp [u]
        positivity
      have hu_tend : Filter.Tendsto u Filter.atTop (nhds z) := by
        refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
        rw [tendsto_pi_nhds]
        intro i
        by_cases hi : i = 1
        · subst hi
          have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [u, hz] using ht
        · simp [hi]
      exact mem_closure_of_tendsto hu_tend (Filter.Eventually.of_forall hu_mem)
