import AlgebraicFPP.CartanRootTransport
import ClassicalFPP.ProductCompactCartan
import AlgebraicFPP.CompactChamber
import ClassicalFPP.InfinitesimalCharacter

/-! When the compact Lie algebra is the whole Lie algebra, its chosen
Cartan and chamber determine the full Cartan and chamber. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

variable (hall : P.k = ⊤)

def compactEquiv (hall : P.k = ⊤) : 𝔤 ≃ₗ⁅ℂ⁆ P.k where
  toFun x := ⟨x,by rw [hall]; trivial⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def fullTransport : CartanTransport (D.h.comap (compactEquiv hall).toLieHom) D.h where
  F := compactEquiv hall
  e := cartanComapEquiv (compactEquiv hall) D.h
  eq _ := rfl

def fullOfCompact : PositiveCartan 𝔤 := by
  letI := cartan_comap_isCartan (compactEquiv hall) D.h
  let R := D.fullTransport hall
  refine ⟨_,R.e.symm D.positiveElement,?_⟩
  intro a
  exact D.regular (R.root a)

local notation "C" => D.fullOfCompact hall

def compactRoots : (C).h.root ≃ D.h.root :=
  letI := cartan_comap_isCartan (compactEquiv hall) D.h
  (D.fullTransport hall).roots

def compactLift : D.h ≃ₗ⁅ℂ⁆ (C).h := (D.fullTransport hall).e.symm

theorem compactLift_apply (T : D.h) : (D.compactLift hall T).val = T.val.val := rfl

theorem compactRoots_apply (a : (C).h.root) (T : D.h) :
    (D.compactRoots hall a).val T = a.val (D.compactLift hall T) := rfl

theorem compactRoots_positive (a : (C).h.root) : (C).rootBase.IsPos a ↔
    0 < ((D.compactRoots hall a).val D.positiveElement).re :=
  (C).rootBase_isPos_iff a

/-- The normalization by the bracket of two opposite root vectors
agrees with the ambient Killing coroot. -/
theorem compactRoots_coroot (a : (C).h.root) :
    D.compactLift hall (D.coroot (D.compactRoots hall a)) = (C).rootSystem.coroot a := by
  let b := D.compactRoots hall a
  obtain ⟨x,y,hxy⟩ := D.coroot_bracket b
  let R : CartanTransport (C).h D.h := D.fullTransport hall
  have hp : R.F.symm x.val ∈ rootSpace (C).h (a.val : (C).h → ℂ) := by
    have he := R.symm.rootSpace_map x.property
    change R.F.symm x.val ∈ rootSpace (C).h ((R.symm.root (R.root a)).val : (C).h → ℂ) at he
    rwa [R.root_symm] at he
  have hn : R.F.symm y.val ∈ rootSpace (C).h (-(a.val : (C).h → ℂ)) := by
    have he := R.symm.rootSpace_map y.property
    change R.F.symm y.val ∈ rootSpace (C).h (-((R.symm.root (R.root a)).val : (C).h → ℂ)) at he
    rwa [R.root_symm] at he
  apply IsKilling.eq_coroot_of_mem_corootSpace_of_two a.val
  · apply (mem_corootSpace a.val).mpr
    apply Submodule.subset_span
    exact ⟨_,hp,_,hn,congrArg Subtype.val hxy⟩
  · exact D.coroot_normalized b

end CompactWeightData
end ClassicalFPP
