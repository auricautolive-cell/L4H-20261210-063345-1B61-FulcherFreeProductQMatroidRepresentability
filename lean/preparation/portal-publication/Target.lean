import Mathlib

open Module

/-- The rank axioms for a q-matroid on a coordinate vector space. -/
def FulcherFreeProduct.IsQMatroidRank {F : Type} [Field F] {n : ℕ}
    (ρ : Submodule F (Fin n → F) → ℕ) : Prop :=
  (∀ U, ρ U ≤ finrank F U) ∧
  (∀ U V, U ≤ V → ρ U ≤ ρ V) ∧
  (∀ U V, ρ (U ⊔ V) + ρ (U ⊓ V) ≤ ρ U + ρ V)

/-- The matrix rank on a subspace uses the columns of a basis over the base field. -/
noncomputable def FulcherFreeProduct.representedRank {F K : Type}
    [Field F] [Field K] [Algebra F K] {r n : ℕ}
    (G : Matrix (Fin r) (Fin n) K) (U : Submodule F (Fin n → F)) : ℕ :=
  (G * Matrix.of fun (j : Fin n) (i : Fin (finrank F U)) =>
    algebraMap F K ((Module.finBasis F U i : Fin n → F) j)).rank

/-- One matrix over a finite extension represents the rank on all subspaces. -/
def FulcherFreeProduct.IsRepresentable {F : Type} [Field F] {n : ℕ}
    (ρ : Submodule F (Fin n → F) → ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
    (r : ℕ) (G : Matrix (Fin r) (Fin n) K),
    ∀ U, FulcherFreeProduct.representedRank G U = ρ U

/-- Identify the coordinates of the ambient space with the two ordered blocks. -/
def FulcherFreeProduct.splitCoordinates {F : Type} [Field F] {m n : ℕ} :
    (Fin (m + n) → F) ≃ₗ[F] (Fin m → F) × (Fin n → F) :=
  (LinearEquiv.piCongrLeft' F (fun _ : Fin (m + n) => F) finSumFinEquiv.symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) F F)

/-- Independence in the free product, as in Fulcher's Definition 2.8. -/
def FulcherFreeProduct.IsFreeProductIndependent {F : Type} [Field F] {m n : ℕ}
    (ρ₁ : Submodule F (Fin m → F) → ℕ) (ρ₂ : Submodule F (Fin n → F) → ℕ)
    (X : Submodule F (Fin (m + n) → F)) : Prop :=
  let split := (FulcherFreeProduct.splitCoordinates (F := F) (m := m) (n := n)).toLinearMap
  let π₁ := (LinearMap.fst F (Fin m → F) (Fin n → F)).comp split
  let π₂ := (LinearMap.snd F (Fin m → F) (Fin n → F)).comp split
  let X₁ := (X ⊓ π₂.ker).map π₁
  let X₂ := X.map π₂
  ρ₁ X₁ = finrank F X₁ ∧ finrank F X₂ - ρ₂ X₂ ≤ ρ₁ ⊤ - ρ₁ X₁

open FulcherFreeProduct in
/-- Fulcher's question on representability of free products, arXiv:2603.13550v1, §1. -/
def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m n : ℕ)
    (ρ₁ : Submodule F (Fin m → F) → ℕ) (ρ₂ : Submodule F (Fin n → F) → ℕ),
    IsQMatroidRank ρ₁ → IsQMatroidRank ρ₂ → IsRepresentable ρ₁ → IsRepresentable ρ₂ →
    ∃ ρ : Submodule F (Fin (m + n) → F) → ℕ,
      IsQMatroidRank ρ ∧ IsRepresentable ρ ∧
        ∀ X, ρ X = finrank F X ↔ IsFreeProductIndependent ρ₁ ρ₂ X
