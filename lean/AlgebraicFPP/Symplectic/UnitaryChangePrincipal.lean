import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.UnitaryChangeBlock
import AlgebraicFPP.Symplectic.ZuckermanLiePull

/-! Transfer of the angular character and both adjunctions for the
principal series on the block Levi. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm


namespace BlockInductionCoordinates

variable {C} {d : UnitaryBlockDatum p q} {S T : Type}
    [CommRing S] [HopfAlgebra ℂ S] [CommRing T] [HopfAlgebra ℂ T]
    (U : C.BlockInductionCoordinates d S T)

local notation "e₁" => restrictEquiv (j₀) U.parabolic
local notation "e₂" => restrictEquiv (j₀) U.levi
local notation "e₃" => restrictEquiv (j₀) U.radical
local notation "e₄" => restrictEquiv (j₀) U.borel
local notation "σ₀" => U.restriction.comp (φ).symm.toBialgHom
local notation "U₁" => U.changeBlock D
local notation "i₀" => U.ambientPair.inLie_identifies (j₀)
local notation "i₁" => U.parabolicPair.inLie_identifies (e₁)
local notation "i₂" => U.leviPair.inLie_identifies (e₂)
local notation "i₃" => U.splitLeviPair.inLie_identifies (e₂)
local notation "i₄" => U.borelPair.inLie_identifies (e₄)
local notation "hS" => U.ambientPairPresentation.separates
local notation "hT" => U.splitLeviPairPresentation.separates

theorem split_entry (i k : Fin (p+q)) :
    ((U₁).cartanRestriction.comp (U₁).restriction)
        (D.splitCompactMatrix (U₁).splitBasis i k) =
      (U.cartanRestriction.comp U.restriction) (C.splitCompactMatrix U.splitBasis i k) := by
  change U.cartanRestriction (U.restriction ((φ).symm (D.splitCompactMatrix U.splitBasis i k))) =
    U.cartanRestriction (U.restriction (C.splitCompactMatrix U.splitBasis i k))
  rw [← C.change_splitMatrix D,(φ).symm_apply_apply]

theorem change_inducing {W : Representations.{0} U.borelPair}
    (hw : U.HasInducingCharacter W) :
    (U₁).HasInducingCharacter ((i₄).pull (hT) W) := by
  obtain ⟨hd,hx,a,ha,hk⟩ := hw
  refine ⟨hd,?_,a,ha,?_⟩
  · intro x v
    have he : C.lie ((e₄) x : g) = D.lie (x : h) := C.change_lie D x
    have h := hx ((e₄) x) v
    rw [he] at h
    exact h
  · intro k v
    let v₀ : W.V := v
    have hp := (i₄).point (hT) W k v₀
    let g (i : Fin (p + q)) : ℂ :=
      k ((U.cartanRestriction.comp U.restriction) (C.splitCompactMatrix U.splitBasis i i)) ^ a i
    let g' (i : Fin (p + q)) : ℂ :=
      k (((U₁).cartanRestriction.comp (U₁).restriction) (D.splitCompactMatrix (U₁).splitBasis i i)) ^ a i
    have hprod : (∏ i, g i) = ∏ i, g' i :=
      Finset.prod_congr rfl (fun i _ ↦ congrArg (fun z : T ↦ k z ^ a i) (U.split_entry D i i).symm)
    exact hp.trans ((hk k v₀).trans (congrArg (fun z : ℂ ↦ z • v₀) hprod))

theorem change_principal {Z : Representations.{0} U.leviPair} (hz : U.IsPrincipalSeries Z) :
    (U₁).IsPrincipalSeries ((i₂).pull (hS) Z) := by
  obtain ⟨W,M,e,hw,hm,he⟩ := hz
  refine ⟨(i₄).pull (hT) W,(i₃).pull (hT) M,e,U.change_inducing D hw,?_,?_⟩
  · exact (i₃).coinduced (hT) (i₄) (LieSubalgebra.inclusion U.borel_le)
      (LieSubalgebra.inclusion (U₁).borel_le) (fun _ ↦ rfl) hm
  · exact (i₂).pull_zuckerman (hS) (i₃) (hT) he

end BlockInductionCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates
