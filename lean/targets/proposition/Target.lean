import Mathlib

def wishpool_target_prop : Prop := (
(
  let Position := Fin 3 → ℝ
  let Phase := Position × Position
  let e : Fin 3 → Position := fun i j => if j = i then 1 else 0
  let dx : (Position → ℝ) → Position → Fin 3 → ℝ :=
    fun f x i => fderiv ℝ f x (e i)
  let poisson : (Phase → ℝ) → (Phase → ℝ) → Phase → ℝ :=
    fun f h z =>
      Finset.univ.sum (fun i : Fin 3 =>
        fderiv ℝ f z (e i, 0) * fderiv ℝ h z (0, e i) -
        fderiv ℝ f z (0, e i) * fderiv ℝ h z (e i, 0))
  ∃ (U : Set Position) (G : Position → Fin 3 → Fin 3 → ℝ)
      (A : Position → Fin 3 → ℝ) (c : ℝ) (F : Fin 5 → Phase → ℝ)
      (S : Fin 5 → Finset (Fin 3 → ℕ))
      (a : Fin 5 → (Fin 3 → ℕ) → Position → ℝ),
    let phase : Set Phase := Set.prod U (Set.univ : Set Position)
    let H : Phase → ℝ := fun z =>
      (1 / 2 : ℝ) * (Finset.univ.sum (fun i : Fin 3 =>
        Finset.univ.sum (fun j : Fin 3 =>
          G z.1 i j * (z.2 i + A z.1 i) * (z.2 j + A z.1 j)))) + c
    IsOpen U ∧
    (∀ i j, ContDiffOn ℝ ⊤ (fun x => G x i j) U) ∧
    (∀ i, ContDiffOn ℝ ⊤ (fun x => A x i) U) ∧
    (∀ x ∈ U, ∀ i j, G x i j = G x j i) ∧
    (∀ x ∈ U, ∀ v : Position,
      (∀ i, Finset.univ.sum (fun j : Fin 3 => G x i j * v j) = 0) → v = 0) ∧
    (∃ x ∈ U, ∃ i j, dx (fun y => A y j) x i - dx (fun y => A y i) x j ≠ 0) ∧
    (∀ k, ContDiffOn ℝ ⊤ (F k) phase) ∧
    (∀ k, ∀ α ∈ S k, ContDiffOn ℝ ⊤ (a k α) U) ∧
    (∀ k, ∀ z ∈ phase,
      F k z = (S k).sum (fun α =>
        a k α z.1 * Finset.univ.prod (fun i : Fin 3 => z.2 i ^ α i))) ∧
    (∀ k, ∀ z ∈ phase, poisson (F k) H z = 0) ∧
    phase ⊆ closure {z ∈ phase | LinearIndependent ℝ (fun k => fderiv ℝ (F k) z)}
)
)
