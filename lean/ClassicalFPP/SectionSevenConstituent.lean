import ClassicalFPP.HighestTensorComponent
import ClassicalFPP.CompactLowestTypeCost
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.RationalTangent

/-! A necessary condition on the highest weight of a constituent
of a rational compact tensor product. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {μ ν : CompactType A₀} {χ : Dual ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀


variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {I : Type} [Fintype I]

/-- The rational compact tensor of a defining representation and
an irreducible compact type. -/
abbrev compactTensor (c : RationalRepresentation A₀ V) (μ : CompactType A₀) :
    RationalRepresentation A₀ (V ⊗[ℂ] (Fin μ.dim → ℂ)) :=
  letI := c
  letI := μ.action
  TauCeti.Comodule.tensor ℂ (A) V (Fin μ.dim → ℂ)

include C in
/-- Any highest weight in the tensor differs from the second
factor's highest weight by a weight of the first factor.
Here `λ i` denotes a weight in the dual of the first factor. -/
theorem compact_constituent (c : RationalRepresentation A₀ V)
    (b : Basis I ℂ (Dual ℂ V)) (ω : I → Dual ℂ D.h)
    (hb : ∀ i (Y : D.h) (x : V), -b i (P.compactRationalAction c Y x) = ω i Y * b i x)
    (hμ : D.IsHighestWeight μ χ) (hν : ν.Occurs (compactTensor c μ))
    {ψ : Dual ℂ D.h} (hψ : D.IsHighestWeight ν ψ) :
    ∃ i : I, ψ + ω i = χ := by
  let _ := c
  let _ := μ.action
  let _ := ν.action
  let M := Fin μ.dim → ℂ
  let d := compactTensor c μ
  let _ := d
  let _ : LieRingModule P.k V := LieRingModule.compLieHom _ (P.compactRationalAction c)
  let _ : LieModule ℂ P.k V := LieModule.compLieHom _ (P.compactRationalAction c)
  let _ : LieRingModule P.k M := LieRingModule.compLieHom _ (P.compactRationalAction μ.action)
  let _ : LieModule ℂ P.k M := LieModule.compLieHom _ (P.compactRationalAction μ.action)
  obtain ⟨f,hf⟩ := hν
  obtain ⟨v,hv,hv₁,hv₂⟩ := hψ
  have hact (Y : P.k) (z : V ⊗[ℂ] M) : P.compactRationalAction d Y z = ⁅Y,z⁆ := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,lie_add,hx,hy]
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right]
      exact differential_tensor (P.compactTangentEquiv Y) x y
  have hmap (Y : P.k) : ⁅Y, f v⁆ = f (P.compactRationalAction ν.action Y v) :=
    (hact Y (f v)).symm.trans (differential_natural (P.compactTangentEquiv Y) f v)
  let n := positiveRootSubalgebra D.h D.positiveElement
  have ht : IsHighestWeightVector D.h n ψ (f v) := by
    refine ⟨fun hz ↦ hv (simple_hom_injective ν.action d ν.simple.2 f hf
      (hz.trans (map_zero f).symm)),(LieModule.mem_weightSpace _ _).mpr ?_,?_⟩
    · intro Y
      exact (hmap Y).trans ((congrArg f (hv₁ Y)).trans (f.map_smul _ _))
    intro Y hY
    exact (hmap Y).trans ((congrArg f (hv₂ ⟨Y,hY⟩)).trans (map_zero f))
  have hn : n.toSubmodule ≤ ⨆ z ∈ {z : ℂ | 0 < z.re},
      (LieAlgebra.ad ℂ P.k (D.positiveElement : P.k)).eigenspace z := by
    change (⨆ a : Dual ℂ D.h, ⨆ (_ : 0 < (a D.positiveElement).re),
      rootSpace D.h (a : D.h → ℂ)).toSubmodule ≤ _
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
    exact Submodule.mem_iSup_of_mem (a D.positiveElement)
      (Submodule.mem_iSup_of_mem ha (Module.End.mem_eigenspace_iff.mpr
        (C.compactRootSpace_lie_eq_smul a hx D.positiveElement)))
  have hb' : ∀ i (Y : D.h), ⁅(Y : P.k), b i⁆ = ω i Y • b i :=
    fun i Y ↦ LinearMap.ext (hb i Y)
  obtain ⟨i,u,hu⟩ := exists_highest_component_of_tensor D.h n D.positiveElement
    hn b ω hb' ψ (f v) ht
  exact ⟨i, C.compactType_highestWeight_eq μ _ χ
    ⟨u,hu.1,(LieModule.mem_weightSpace _ _).mp hu.2.1,fun Y ↦ hu.2.2 Y Y.property⟩ hμ⟩

end ClassicalFPP.SectionSeven
