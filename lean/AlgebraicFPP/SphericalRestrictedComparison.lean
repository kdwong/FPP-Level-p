import AlgebraicFPP.SphericalCyclicRestriction
import AlgebraicFPP.CyclicCoefficientLift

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

/-- A simple subquotient containing the constant function has the
required trace identity if the indicated compact covariants are in
the Lie span of that function. The other constituents of the inducing
module play no role. -/
theorem restricted_comparison
    (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    {C : HC.{0} R.pair} (j : C.obj ⟶ D.principal σ₀)
    (hj : Function.Injective (GK.linear j)) (u : C.obj.V)
    (hu : GK.linear j u = D.constant σ₀)
    (q : C ⟶ J)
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
      H.toForm (GK.linear q.hom u) (GK.linear q.hom u))
    (hd : 0 < d) (hν : Antitone ν)
    (hgen : ∀ (v : Diagonal n) (w : Fin τ.dim → ℂ), D.coefficients σ₀ v w ∈
      cyclicSpace (D.principal σ₀).lieAction (D.constant σ₀))
    (hs : ∀ (a c i j : I) (w : Fin τ.dim → ℂ),
      B (D.coefficients Fin.revPerm (diagonalUnit (Equiv.swap a c i)) w)
        (D.coefficients σ₀ (diagonalUnit (Equiv.swap a c j)) w) =
      B (D.coefficients Fin.revPerm (diagonalUnit i) w)
        (D.coefficients σ₀ (diagonalUnit j) w))
    (hp : ∀ v, v ≠ 0 → 0 < D.compactTrace B v v)
    (hp₀ : 0 < (B (D.constant Fin.revPerm) (D.constant σ₀)).re)
    (U : CompactType A)
    (f : (R.action U.action).IntertwiningMap C.obj.compactAction)
    (z : Fin U.dim → ℂ) (hz : f z = u) :
    ∃ M : SphericalComparison R γ J U τ ν d, M.form = H := by
  have hmem : GK.linear q.hom u ∈ U.isotypic (inCoordinates R J).coaction := by
    rw [← inCoordinates_isotypic R J U,← hz]
    exact evaluation_mem q (τ := R.action U.action) f z
  have lift (v : Diagonal n) := lift_cyclic_map j u hj
    (R.action τ.action) (D.coefficients σ₀ v) (by rw [hu]; exact hgen v)
  choose b hb hcyc using lift
  obtain ⟨t,ht,htrace⟩ := D.compactTrace_scalar B hs hp
  refine ⟨{ principal := C
            quotient := q
            form := H
            base := ⟨_,hmem⟩
            positive := by rw [h₀] at hp₀; exact hp₀
            dimension_pos := hd
            reciprocity := b
            scale := t
            scale_pos := ht
            image := ?_ }, rfl⟩
  intro v
  rw [← htrace,compactTrace_apply]
  apply Finset.sum_congr rfl
  intro i _
  let w : Fin τ.dim → ℂ := Pi.single i 1
  have h := D.restricted_cyclic_comparison ha j hj u hu q H e he B hK hline hf hB
    h₀ (b v w) (hcyc v w) (b v w)
  rw [hb,D.reduced_coefficient hd hν he] at h
  exact congrArg Complex.re h.symm

end SphericalInduction
end SectionNine
end ClassicalFPP
