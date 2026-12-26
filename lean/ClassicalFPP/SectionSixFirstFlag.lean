import ClassicalFPP.SectionSixColumnTrace

/-! The changed first column, including the zero weight of the odd defining module. -/

noncomputable section
open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {K C V W : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : K →* WithConv (C →ₐ[ℂ] ℂ)} {Y : AlgebraicGroupLieAlgebra ℂ C}

open Representation HasRegularDifferential
variable {m n : ℕ}

private theorem exterior_weight {ρ : Representation ℂ K V} {D : Module.End ℂ V}
    (hd : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) (D x))
    {v : Fin n → V} {a : Fin n → ℂ} (hv : ColumnDiagonal D v a)
    (z : ⋀[ℂ]^m V) (h : m = n)
    (hz : (z : ExteriorAlgebra ℂ V) = ExteriorAlgebra.ιMulti ℂ n v) :
    HasRegularDifferential κ Y (fun k ↦ columnAction ρ m k z) ((∑ i, a i) • z) := by
  subst m
  have : z = exteriorPower.ιMulti ℂ n v := Subtype.ext hz
  rw [this]
  exact exterior_diagonal hd hv

namespace IntegralDatum
attribute [local instance] axisOrder
variable {R : IntegralDatum} {D : Module.End ℂ R.SmallSpace}
  {a : Fin R.r → ℂ} {ρ : Representation ℂ K R.SmallSpace}
  {v : Fin n → (Fin R.f → ℂ)} {z : Fin n → ℂ}

/-- Each additional entry of the first column may acquire components
on its companions and on any of the prescribed planes. -/
def LineFlag (D : Module.End ℂ R.SmallSpace) (v : Fin n → (Fin R.f → ℂ)) (z : Fin n → ℂ) : Prop :=
  ∀ i, D (R.includeLines (v i)) - z i • R.includeLines (v i) ∈ Submodule.span ℂ
    (Set.range R.isotropicBasis ∪ (R.includeLines ∘ v) '' {j | j ≠ i})

theorem LineFlag.append (h : LineFlag D v z) (hp : PlaneFlag D a) :
    ColumnDiagonal D (Fin.append (R.includeLines ∘ v) R.isotropicBasis) (Fin.append z a) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    refine Submodule.span_mono ?_ (h i)
    rintro _ (⟨j, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨Fin.natAdd n j, show Fin.natAdd n j ≠ i.castAdd R.r by
        intro he
        have := congrArg Fin.val he
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega, Fin.append_right ..⟩
    · exact ⟨j.castAdd R.r, fun e ↦ hj (Fin.ext (congrArg (@Fin.val (n + R.r)) e)), Fin.append_left ..⟩
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    refine Submodule.span_mono ?_ (hp i)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨Fin.natAdd n j, fun e ↦ (show j < i from hj).ne (Fin.natAdd_injective _ _ e),
      Fin.append_right ..⟩

theorem plane_vector (R : IntegralDatum) :
    R.planes = exteriorPower.ιMulti ℂ R.r R.isotropicBasis := by
  let S : Set.powersetCard (Fin R.r) R.r := ⟨Finset.univ, Finset.card_fin _⟩
  have he : (fun i : Fin R.r ↦ i) = S.val.orderEmbOfFin S.prop :=
    Finset.orderEmbOfFin_unique _ (fun _ ↦ Finset.mem_univ _) strictMono_id
  change exteriorPower.ιMulti ℂ R.r (R.isotropicBasis ∘ S.val.orderEmbOfFin S.prop) = _
  rw [← he]
  rfl

theorem fill_vector (R : IntegralDatum) (v : Fin n → (Fin R.f → ℂ)) :
    (R.fill n (exteriorPower.ιMulti ℂ n v) : ExteriorAlgebra ℂ R.SmallSpace) =
      ExteriorAlgebra.ιMulti ℂ (n + R.r) (Fin.append (R.includeLines ∘ v) R.isotropicBasis) := by
  rw [fill, fillColumn_coe, plane_vector, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

theorem LineFlag.weight (h : LineFlag D v z) (hp : PlaneFlag D a)
    (hd : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) (D x)) :
    HasRegularDifferential κ Y (fun k ↦ R.columnRepresentation ρ n k
      (R.filledTensor R.furtherPlanes n (exteriorPower.ιMulti ℂ n v)))
      (((∑ i, z i) + ∑ i, (R.l i : ℂ) * a i) •
        R.filledTensor R.furtherPlanes n (exteriorPower.ιMulti ℂ n v)) := by
  have hx := exterior_weight hd (h.append hp) _ (Nat.add_comm R.r n) (R.fill_vector v)
  rw [Fin.sum_univ_add] at hx
  simp only [Fin.append_left, Fin.append_right] at hx
  have hy := hx.tensor_weight (hp.further_planes hd)
  rw [add_assoc, plane_trace] at hy
  exact hy

end IntegralDatum
end ClassicalFPP.SectionSix
