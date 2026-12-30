import ClassicalFPP.CartanWeightEvaluation
import ClassicalFPP.SectionEightExterior

/-! Compact weights on both lattices and the exterior-square coroot bound. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))

def weight (m : Fin n → ℤ) : Module.Dual ℂ D.h :=
  realCoordinateWeightMap C.basis fun i ↦ (m i : ℝ) / 2

theorem weight_dominant {m : Fin n → ℤ} (hm : Antitone m)
    (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
    0 ≤ (C.weight m (D.coroot α)).re := by
  obtain ⟨i,j,hij,he⟩ := C.positive_coroot α ha
  have he' (k) : C.basis k (D.coroot α) =
      (if i = k then 1 else 0) + (if j = k then -1 else 0) := by
    rw [he,sub_eq_add_neg]
    split_ifs <;> simp
  rw [weight,pair_eval C.basis _ _ _ _ _ he']
  have h : (m j : ℝ) ≤ m i := by exact_mod_cast hm hij.le
  simp
  linarith

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

include C in
theorem spectrum_bound (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re)
    (t : ℂ) (x : 𝔤) (hp : x ∈ P.p) (hx : x ≠ 0)
    (ht : ⁅((D.coroot α : P.k) : 𝔤),x⁆ = t • x) : t.re ≤ 1 := by
  obtain ⟨i,j,hij,he⟩ := C.positive_coroot α ha
  obtain ⟨a,b,hab,h|h⟩ := C.spectrum (D.coroot α) t x hp hx ht
  · rw [h,he,he]
    split_ifs <;> norm_num
    grind
  rw [h,he,he]
  split_ifs <;> norm_num
  grind

/-- The two signs of an exterior-square change in the doubled lattice. -/
def exteriorShift (m : Fin n → ℤ) (i j : Fin n) (ε : ℤ) (k : Fin n) : ℤ :=
  m k + if k = i ∨ k = j then 2 * ε else 0

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem weight_change (m : Fin n → ℤ) {i j : Fin n} (hij : i ≠ j) (ε : ℤ) :
    C.weight (exteriorShift m i j ε) - C.weight m = (ε : ℂ) • (C.basis i + C.basis j) := by
  apply C.basis.repr.injective
  ext k
  rw [weight,weight,map_sub,Finsupp.sub_apply,realCoordinateWeightMap_coefficients,
    realCoordinateWeightMap_coefficients,map_smul,Finsupp.smul_apply,map_add,Finsupp.add_apply,
    Module.Basis.repr_self,Module.Basis.repr_self,Finsupp.single_apply,Finsupp.single_apply]
  rcases eq_or_ne k i with rfl|hki
  · simp [exteriorShift,smul_eq_mul,hij.symm]
    ring
  rcases eq_or_ne k j with rfl|hkj
  · simp [exteriorShift,smul_eq_mul,hij]
    ring
  simp [exteriorShift,hki,hkj,hki.symm,hkj.symm]

end StarCoordinates
end ClassicalFPP.SectionEight
