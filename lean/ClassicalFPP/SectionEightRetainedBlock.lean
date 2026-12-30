import ClassicalFPP.SectionEightScalarRow
import ClassicalFPP.SectionEightResidualPieri

/-! Restriction of the two exterior-square changes to the retained block. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight

variable {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} {t ε : ℤ}

local notation "S" => Sites.ofWeight m hm hp

/-- The compact sites of the determinant line of exponent $t/2$. -/
abbrev scalarSites (d : ℕ) (t : ℤ) : Sites (Fin d) :=
  Sites.ofWeight (fun _ ↦ t) antitone_const (fun _ _ ↦ rfl)

local notation "S₀" => scalarSites d t

theorem Retains.longest_scalar (L : Retains (S) d t) : Longest (S₀) d t :=
  longest_full_iff.mpr ⟨L.bound.1,L.bound.2,L.short,fun _ ↦ rfl⟩

theorem Retains.scalar_val (L : Retains (S) d t) (k : Fin d) :
    (S₀).val k = (S).val (L.index k) := by
  rw [L.val_index]
  simp only [scalarSites,Sites.ofWeight,block]
  omega

theorem Permitted.scalar (h : Permitted (S) d t ε) (L : Retains (S) d t) :
    Permitted (S₀) d t ε :=
  ⟨h.sign,h.toward,fun i ↦ by rw [L.scalar_val]; exact h.boundary _⟩

variable {A g A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} {D : CompactWeightData P}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d)

namespace Retains

/-- Extension by zero on the complementary compact coordinates. -/
def extendWeight (L : Retains (S) d t) :
    Module.Dual ℂ D₁.h →ₗ[ℂ] Module.Dual ℂ D.h :=
  C₁.basis.constr ℂ fun i ↦ C.basis (L.index i)

theorem extendWeight_basis (L : Retains (S) d t) (k : Fin d) :
    L.extendWeight C C₁ (C₁.basis k) = C.basis (L.index k) := by
  rw [extendWeight,Module.Basis.constr_basis]

/-- The change in the ambient highest weight is exactly the extension
of the change in the residual highest weight. -/
theorem extended_change (L : Retains (S) d t) (hd : 2 ≤ d) (h : Permitted (S) d t ε) :
    L.extendWeight C C₁ (C₁.weight (newRow (S₀) (fun _ ↦ t) d t ε)) -
      L.extendWeight C C₁ (C₁.weight (fun _ ↦ t)) =
      C.weight (newRow (S) m d t ε) - C.weight m := by
  obtain ⟨i,j,hij,he⟩ := edge_iff_pair L hd h.sign
  have ha : newRow (S) m d t ε = StarCoordinates.exteriorShift m (L.index i) (L.index j) ε := by
    funext k
    simp only [newRow,increment,StarCoordinates.exteriorShift,he]
  have hf (k : Fin d) : edge (S₀) d t ε k ↔ k = i ∨ k = j := by
    have hb : edge (S₀) d t ε k ↔ edge (S) d t ε (L.index k) := by
      simp only [edge,L.scalar_val]
    rw [hb,he,L.injective.eq_iff,L.injective.eq_iff]
  have hb : newRow (S₀) (fun _ ↦ t) d t ε =
      StarCoordinates.exteriorShift (fun _ ↦ t) i j ε := by
    funext k
    simp only [newRow,increment,StarCoordinates.exteriorShift,hf]
  rw [ha,hb,← map_sub,C.weight_change _ (L.injective.ne hij),C₁.weight_change _ hij,
    map_smul,map_add,L.extendWeight_basis,L.extendWeight_basis]

end Retains
end ClassicalFPP.SectionEight
