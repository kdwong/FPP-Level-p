import ClassicalFPP.SectionSevenCompactTensor
import ClassicalFPP.SectionSevenRationalHighest
import ClassicalFPP.RationalTangent

/-! Producing the compact type of a prescribed tensor weight. -/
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

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]


theorem compact_tensor_highest_type
    (hA : AlgebraicPointsSeparate (A)) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (μ : CompactType A₀) {χ ν : Module.Dual ℂ D.h} (hμ : D.IsHighestWeight μ χ)
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (d : RationalRepresentation A₀ E) (u : E) (hu : u ≠ 0)
    (hw : ∀ Y : D.h, P.compactRationalAction d Y u = ν Y • u)
    (hb : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      0 ≤ ((χ + ν) (D.coroot α)).re ∧
      ∀ (t : ℂ) (w : E), w ≠ 0 → P.compactRationalAction d (D.coroot α) w = t • w →
        t.re < (χ (D.coroot α)).re + 2) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (χ + ν) ∧
      letI := μ.action
      letI := d
      τ.Occurs (TauCeti.Comodule.tensor ℂ (A) (Fin μ.dim → ℂ) E) := by
  let _ := μ.action
  let _ := d
  let M := Fin μ.dim → ℂ
  let _ : LieRingModule P.k M := LieRingModule.compLieHom _ (P.compactRationalAction μ.action)
  let _ : LieModule ℂ P.k M := LieModule.compLieHom _ (P.compactRationalAction μ.action)
  let _ : LieRingModule P.k E := LieRingModule.compLieHom _ (P.compactRationalAction d)
  let _ : LieModule ℂ P.k E := LieModule.compLieHom _ (P.compactRationalAction d)
  obtain ⟨v,hv,hY,hX⟩ := hμ
  have hv' : IsHighestWeightVector D.h (pos) χ v :=
    ⟨hv,(LieModule.mem_weightSpace _ _).mpr hY,fun X h ↦ hX ⟨X,h⟩⟩
  obtain ⟨t,ht⟩ := compact_highest_tensor D (ν := ν) hv' hu hw hb
  let c := TauCeti.Comodule.tensor ℂ (A) (Fin μ.dim → ℂ) E
  have hc (Y : K) (z : M ⊗[ℂ] E) : P.compactRationalAction c Y z = ⁅Y,z⁆ := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, lie_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right]
      exact differential_tensor (P.compactTangentEquiv Y) x y
  exact rational_highest D hA hconn c hc ht

end ClassicalFPP.SectionSeven
