import AlgebraicFPP.SphericalOrbitCoordinates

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

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule Langlands.LinearAlgebraicGroups

open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)
local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ι : Type} [Fintype ι]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


/-- The map of complex points induced by restriction of regular functions. -/
def inducedCompactMap (R : P.Presentation) : (Pts) →* R.K :=
  R.pointsEquiv.symm.toMonoidHom.comp (pointPullback u)

theorem inducedCompactMap_eval (R : P.Presentation) (p : B →ₐ[ℂ] ℂ) (f : ℂ ⊗[ℝ] A) :
    p (u f) = R.point (inducedCompactMap u R (toConv p)) f := by
  have h := R.pointsEquiv.apply_symm_apply (pointPullback (F := ℂ) u (toConv p))
  exact (DFunLike.congr_fun (congrArg WithConv.ofConv h) f).symm

include hκ in
theorem subgroup_point_mul (p t : Pts) :
    κ (p*t).ofConv = κ p.ofConv * κ t.ofConv := by
  have e (v : Pts) : κ v.ofConv = inducedCompactMap u R v := by
    apply R.pointsEquiv.injective
    apply WithConv.ext
    apply AlgHom.ext
    intro f
    change R.point (κ v.ofConv) f = R.point (inducedCompactMap u R v) f
    exact (hκ v.ofConv f).symm.trans (inducedCompactMap_eval u R v.ofConv f)
  rw [e,e,e,map_mul]

include hκ in
/-- Right invariance of the weight follows solely from the stabilizer
of the grading vector in the original compact group. -/
theorem polarFunction_stabilizer (W : l →ₗ[ℂ] Big) (H : l)
    (hm : ∀ m ∈ M, R.pair.adjoint m H = H)
    (hm' : ∀ m ∈ M, ∃ t : Pts, κ t.ofConv = m) :
    ∀ g ∈ M, ∃ t : Pts,
      (∀ p : Pts, (p*t).ofConv (polarFunction u P W H) = p.ofConv (polarFunction u P W H)) ∧
      ∀ p : Pts, ∃ m ∈ M, κ p.ofConv * g = m * κ (p*t).ofConv := by
  intro g hg
  obtain ⟨t,ht⟩ := hm' g hg
  refine ⟨t,?_,?_⟩
  · intro p
    rw [polarFunction_point u κ hκ,polarFunction_point u κ hκ,subgroup_point_mul u κ hκ,
      ht,map_mul,Module.End.mul_apply,hm _ hg]
  · intro p
    exact ⟨1,M.one_mem,by rw [one_mul,subgroup_point_mul u κ hκ,ht]⟩

end CompactInduction
end SectionNine
end ClassicalFPP
