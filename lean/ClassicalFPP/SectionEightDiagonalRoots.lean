import ClassicalFPP.SectionEightCompactCartan
import AlgebraicFPP.CartanAdjointRoots
import AlgebraicFPP.ImaginaryCompact
import AlgebraicFPP.CompactPair

/-! The full diagonal Cartan before a parabolic is chosen. The adjoint
on the full root system also determines the scalar part of a real diagonal.
Compact differences alone would leave this part undetermined. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  {C : StarCoordinates D n} {x : Fin n → ℝ}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta

/-- A full chamber refining the order of the shifted sites and inducing
the prescribed compact chamber. -/
structure DiagonalChamber (C : StarCoordinates D n) (x : Fin n → ℝ) where
  positive : D.h
  regular : letI := C.diagonal_isCartan
    ∀ α : (diagonalCartan D).root, (α.val (diagonalEquiv D positive)).re ≠ 0
  adapted : letI := C.diagonal_isCartan
    ∀ α : (diagonalCartan D).root, 0 < (α.val (diagonalEquiv D positive)).re →
      0 ≤ (α.val (diagonalEquiv D (C.diagonalElement x))).re
  compact (α : D.h.root) : 0 < (α.val positive).re ↔ 0 < (α.val D.positiveElement).re

def StarCoordinates.chamber (C : StarCoordinates D n) (hx : StrictAnti x) :
    DiagonalChamber C x := by
  let _ := C.diagonal_isCartan
  let h := C.adapted_diagonal hx
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩

namespace DiagonalChamber
variable (T : DiagonalChamber C x)

def cartan : PositiveCartan 𝔤 where
  h := diagonalCartan D
  isCartan := C.diagonal_isCartan
  positiveElement := diagonalEquiv D T.positive
  regular := T.regular

def embed : D.h ≃ₗ⁅ℂ⁆ T.cartan.h := diagonalEquiv D

def element (y : Fin n → ℝ) : T.cartan.h := T.embed (C.diagonalElement y)

theorem element_adapted (α : T.cartan.h.root) (ha : T.cartan.rootBase.IsPos α) :
    0 ≤ (α.val (T.element x)).re :=
  T.adapted α ((T.cartan.rootBase_isPos_iff α).mp ha)

theorem fixed (Z : T.cartan.h) : θ Z.val = Z.val := by
  obtain ⟨H,rfl⟩ := T.embed.surjective Z
  exact (cartan_compact_iff_complexTheta_fixed P _).mp H.val.property

theorem stable : T.cartan.h.map (θ).toLieHom = T.cartan.h := by
  ext X
  constructor
  · rintro ⟨Z,hZ,rfl⟩
    change θ Z ∈ T.cartan.h
    rw [show θ Z = Z from T.fixed ⟨Z,hZ⟩]
    exact hZ
  intro h
  exact ⟨X,h,T.fixed ⟨X,h⟩⟩

def weights (i : J) : Module.Dual ℂ T.cartan.h :=
  (C.weights i).comp T.embed.symm.toLinearEquiv.toLinearMap

theorem diagonal (Z : T.cartan.h) :
    (C.phi.toLieHom Z.val).val = Matrix.diagonal (fun i ↦ T.weights i Z) := by
  obtain ⟨H,rfl⟩ := T.embed.surjective Z
  have he (i : J) : T.weights i (T.embed H) = C.weights i H := by
    change C.weights i (T.embed.symm (T.embed H)) = _
    rw [T.embed.symm_apply_apply]
  exact (C.compact_diagonal H).trans (congrArg Matrix.diagonal (funext he).symm)

/-- Every full root is the difference of two diagonal entries on
distinct, nonopposite axes. -/
theorem root_entries (α : T.cartan.h.root) :
    ∃ i j : J, i ≠ opposite j ∧ T.cartan.rootSystem.root α = T.weights i - T.weights j := by
  let c : J → Bool := fun _ ↦ true
  have hf (X : 𝔤) : matrixTheta c (C.phi.toLieHom X).val = (C.phi.toLieHom X).val :=
    (matrixTheta_eq_self_iff _ _).mpr fun _ _ h ↦ (h rfl).elim
  obtain ⟨i,j,_,hn,_,he⟩ := compactRoot_matrix_entries T.cartan.h _ opposite_twice c
    C.phi.toLieHom C.phi.injective T.weights T.diagonal hf α
  exact ⟨i,j,hn,he⟩

def entry (y : Fin n → ℝ) : J → ℝ := Sum.elim y (-y)

theorem weights_element (y : Fin n → ℝ) (i : J) :
    T.weights i (T.element y) = (entry y i : ℂ) := by
  change C.weights i (T.embed.symm (T.embed (C.diagonalElement y))) = _
  rw [T.embed.symm_apply_apply]
  cases i <;> simp [StarCoordinates.weights,C.diagonalElement_apply,entry]

theorem root_element (α : T.cartan.h.root) :
    ∃ i j : J, ∀ y : Fin n → ℝ, α.val (T.element y) = ((entry y i - entry y j : ℝ) : ℂ) := by
  obtain ⟨i,j,_,he⟩ := T.root_entries α
  refine ⟨i,j,fun y ↦ ?_⟩
  change T.cartan.rootSystem.root α _ = _
  rw [he,LinearMap.sub_apply,T.weights_element,T.weights_element,Complex.ofReal_sub]

theorem real_root (y : Fin n → ℝ) (α : T.cartan.h.root) :
    (α.val (T.element y)).im = 0 := by
  obtain ⟨i,j,he⟩ := T.root_element α
  rw [he,Complex.ofReal_im]

theorem stable_adjoint (hD : D.HasKillingNorm) : P.StableCartan T.cartan := by
  intro Z
  obtain ⟨H,rfl⟩ := T.embed.surjective Z
  obtain ⟨W,hW⟩ := hD.1 H
  change -θ (σ H.val.val) ∈ T.cartan.h
  rw [← hW,show θ W.val.val = W.val.val from T.fixed (T.embed W)]
  exact T.cartan.h.neg_mem (T.embed W).property

/-- A diagonal element whose coordinates are real belongs to the
imaginary compact Cartan. -/
theorem imaginary (hD : D.HasKillingNorm) (y : Fin n → ℝ) :
    ∃ Y : P.kReal, (T.element y).val = Complex.I ⊗ₜ[ℝ] Y.val := by
  let Z := T.element y
  have he : P.adjointCartan T.cartan (T.stable_adjoint hD) Z = Z := by
    apply (Module.evalEquiv ℂ T.cartan.h).injective
    apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := T.cartan.rootSystem))
    intro α
    change T.cartan.rootSystem.root α (P.adjointCartan _ _ Z) = T.cartan.rootSystem.root α Z
    rw [P.adjointCartan_root]
    exact Complex.conj_eq_iff_im.mpr (T.real_root y α)
  have h : -θ (σ Z.val) = Z.val := congrArg Subtype.val he
  apply imaginary_compact_of_involutions _ _ (T.fixed Z)
  apply (θ).injective
  change θ (σ Z.val) = θ (-Z.val)
  rw [map_neg,T.fixed Z]
  exact neg_eq_iff_eq_neg.mp h

end DiagonalChamber
end ClassicalFPP.SectionEight
