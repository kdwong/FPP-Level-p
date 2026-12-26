import ClassicalFPP.SectionSevenReductiveSpan
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.RationalSimpleEquivalentCarrier
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.CompactTypeFromSimple

/-! A highest vector gives an occurring rational compact type
of exactly that weight, using connectedness of the algebraic group. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2850
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)

local notation "K" => P.k
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "pos" => positiveRootSubalgebra D.h D.positiveElement

local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [LieRingModule P.k V] [LieModule ℂ P.k V]

theorem rational_highest
    (hA : AlgebraicPointsSeparate (A))
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (c : RationalRepresentation A₀ V)
    (hact : ∀ Y : P.k, ∀ v : V, P.compactRationalAction c Y v = ⁅Y,v⁆)
    {χ : Module.Dual ℂ D.h} {v : V} (hv : IsHighestWeightVector D.h (pos) χ v) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ χ ∧ τ.Occurs c := by
  let _ := c
  have : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have heq (x : AlgebraicGroupLieAlgebra ℂ (A)) (w : V) :
      lieAction V x w = ⁅P.compactTangentEquiv.symm x,w⁆ := by
    rw [← hact]
    change _ = lieAction V (P.compactTangentEquiv (P.compactTangentEquiv.symm x)) w
    rw [LieEquiv.apply_symm_apply]
  obtain ⟨W,hw,hi⟩ := simple_of_reductive_highest D.h D.positiveElement D.regular hv
  have hW (x : AlgebraicGroupLieAlgebra ℂ (A)) (w : V) (h : w ∈ W.toSubmodule) :
      lieAction V x w ∈ W.toSubmodule := by
    rw [heq]
    exact W.lie_mem h
  let S := lieStableSubcomoduleOfConnected hA hconn W.toSubmodule hW
  have he : S.toSubmodule = W.toSubmodule := rfl
  have hS := simple_subcomodule_of_equiv_irreducible_carrier
    P.compactTangentEquiv.symm heq W S he hi
  let _ := S.instComodule
  obtain ⟨τ,e,hτ⟩ := exists_compactType_equiv_of_simple S.instComodule hS
  let _ := τ.action
  let f : TauCeti.Comodule.Hom ℂ (A) (Fin τ.dim → ℂ) V :=
    S.subtype.comp ⟨e.toLinearMap,hτ⟩
  have hf : Function.Injective f := fun _ _ he ↦ e.injective (Subtype.ext he)
  let w := e.symm (⟨v,hw⟩ : S)
  have hw' : f w = v := congrArg Subtype.val (e.apply_symm_apply (⟨v,hw⟩ : S))
  have hlie (X : K) : f (P.compactRationalAction τ.action X w) = ⁅X,v⁆ := by
    rw [← hact]
    exact (differential_natural (P.compactTangentEquiv X) f w).symm.trans
      (congrArg (P.compactRationalAction c X) hw')
  refine ⟨τ,⟨w,?_,?_,?_⟩, f, ?_⟩
  · intro hz
    exact hv.1 (hw'.symm.trans ((congrArg f hz).trans f.toLinearMap.map_zero))
  · intro Y
    apply hf
    change f (P.compactRationalAction τ.action (Y : K) w) = f.toLinearMap (χ Y • w)
    rw [hlie, map_smul, show f.toLinearMap w = v from hw']
    exact (LieModule.mem_weightSpace _ _).mp hv.2.1 Y
  · intro X
    apply hf
    exact (hlie X).trans ((hv.2.2 X X.property).trans f.toLinearMap.map_zero.symm)
  intro hz
  exact hv.1 (hw'.symm.trans (LinearMap.congr_fun hz w))

end ClassicalFPP.SectionSeven
