import AlgebraicFPP.SphericalCyclic

/-! The multiplicity pairing of the spherical quotient. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace SphericalInduction
variable (D : SphericalInduction R τ ν d)

variable {J : HC.{0} R.pair} {γ : PairConjugation P}
local notation "σ₀" => Equiv.refl (Fin (n+1))

/-- In the ordinary spherical principal series the trace formula for the
quotient follows from the compact realization and Lie equivariance. One
needs cyclicity only for the indicated compact coefficients. -/
theorem comparison
    (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (hC : harishChandra R.pair (D.principal σ₀))
    (q : (⟨D.principal σ₀,hC⟩ : HC.{0} R.pair) ⟶ J)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (e : D.principal σ₀ ⟶ D.principal Fin.revPerm) (he : D.Reduced Fin.revPerm e)
    (B : D.Opposite)
    (hK : ∀ k, (D.principal σ₀).compactAction k (D.constant σ₀) = D.constant σ₀)
    (hline : ∀ x : (D.principal σ₀).V,
      (∀ k, (D.principal σ₀).compactAction k x = x) → ∃ a : ℂ, x = a • D.constant σ₀)
    (hf : ∀ k v, B (D.constant Fin.revPerm) ((D.principal σ₀).compactAction k v) =
        B (D.constant Fin.revPerm) v)
    (hB : ∀ (X : l) x y, B ((D.principal Fin.revPerm).lieAction X x) y =
      B x (-(D.principal σ₀).lieAction (γ.lie X) y))
    (h₀ : B (D.constant Fin.revPerm) (D.constant σ₀) =
      H.toForm (GK.linear q.hom (D.constant σ₀)) (GK.linear q.hom (D.constant σ₀)))
    (hd : 0 < d) (hν : Antitone ν)
    (hgen : ∀ (v : Diagonal n) (j : Fin τ.dim),
      D.coefficients σ₀ v (Pi.single j 1) ∈
        cyclicSpace (D.principal σ₀).lieAction (D.constant σ₀))
    (hs : ∀ (a c i j : I) (w : Fin τ.dim → ℂ),
      B (D.coefficients Fin.revPerm (diagonalUnit (Equiv.swap a c i)) w)
        (D.coefficients σ₀ (diagonalUnit (Equiv.swap a c j)) w) =
      B (D.coefficients Fin.revPerm (diagonalUnit i) w)
        (D.coefficients σ₀ (diagonalUnit j) w))
    (hp : ∀ v, v ≠ 0 → 0 < D.compactTrace B v v)
    (hp₀ : 0 < (B (D.constant Fin.revPerm) (D.constant σ₀)).re)
    (U : CompactType A)
    (j : (R.action U.action).IntertwiningMap (D.principal σ₀).compactAction)
    (z : Fin U.dim → ℂ) (hj : j z = D.constant σ₀) :
    ∃ M : SphericalComparison R γ J U τ ν d, M.form = H := by
  have hu : GK.linear q.hom (D.constant σ₀) ∈ U.isotypic (inCoordinates R J).coaction := by
    rw [← inCoordinates_isotypic R J U,← hj]
    exact evaluation_mem q (τ := R.action U.action) j z
  obtain ⟨t,ht,htrace⟩ := D.compactTrace_scalar B hs hp
  refine ⟨{ principal := ⟨D.principal σ₀,hC⟩
            quotient := q
            form := H
            base := ⟨_,hu⟩
            positive := by rw [h₀] at hp₀; exact hp₀
            dimension_pos := hd
            reciprocity := D.coefficients σ₀
            scale := t
            scale_pos := ht
            image := ?_ }, rfl⟩
  intro v
  rw [← htrace,compactTrace_apply]
  apply Finset.sum_congr rfl
  intro i _
  let x := D.coefficients σ₀ v (Pi.single i 1)
  have h := D.cyclic_comparison ha hC q H e he B hK hline hf hB h₀ x (hgen v i) x
  unfold x at h
  rw [D.reduced_coefficient hd hν he] at h
  exact congrArg Complex.re h.symm

end SphericalInduction
end SectionNine
end ClassicalFPP
