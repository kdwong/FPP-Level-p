import ClassicalFPP.SectionEightRetainedEmbedding

/-! The two Cartan projections of a retained summand. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Retains
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g B A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) d t)
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d) (U : BottomLayerCartan D Q)


local notation "H₁" => L.compactRestriction C C₁

variable {S : Type} [LieRing S] [LieAlgebra ℂ S]
  (e : ((ℂ ⊗[ℝ] g₁) × S) ≃ₗ⁅ℂ⁆ Q.l)
  (h : L.OnRetainedBlock C C₁ e)
local notation "j" => Q.leviPair.inclusion
local notation "G" => ℂ ⊗[ℝ] g₁

include h in
theorem retained_lie (H : D.h) (X : ℂ ⊗[ℝ] g₁) :
    ⁅(j) (U.tangent H),e (X,0)⁆ = e (⁅((H₁) H).val.val,X⁆,0) := by
  apply Subtype.ext
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi ⁅((j) (U.tangent H)).val,(e (X,0)).val⁆).val =
    (C.phi (e (⁅((H₁) H).val.val,X⁆,0)).val).val
  rw [show ((j) (U.tangent H)).val = H.val.val from U.tangent_eq H, LieEquiv.map_lie]
  change ⁅(C.phi H.val.val).val,(C.phi (e (X,0)).val).val⁆ = _
  rw [C.diag]
  have hX := h ⁅((H₁) H).val.val,X⁆
  rw [LieEquiv.map_lie] at hX
  change ExtendsBlock L.doubleIndex ⁅(C₁.phi ((H₁) H).val.val).val,(C₁.phi X).val⁆ _ at hX
  rw [C₁.diag] at hX
  exact ((h X).diagonal_lie (L.doubleIndex_entry C C₁ H)).unique hX

include h in
theorem retained_first (H : D.h) :
    (e.symm ((j) (U.tangent H))).1 = ((H₁) H).val.val := by
  apply LieModule.ext_of_isFaithful (R := ℂ) (G)
  intro X
  have he := congrArg e.symm (L.retained_lie C C₁ U e h H X)
  rw [LieEquiv.map_lie,e.symm_apply_apply,e.symm_apply_apply] at he
  exact congrArg Prod.fst he

include h in
theorem retained_second (i : Fin d) :
    (e.symm ((j) (U.tangent (C.coords.symm (Pi.single (L.index i) 1))))).2 = 0 := by
  let H := C.coords.symm (Pi.single (L.index i) 1)
  let Y := C₁.coords.symm (Pi.single i 1)
  have hh : (j) (U.tangent H) = e (Y.val.val,0) := by
    apply Subtype.ext
    apply C.phi.injective
    apply Subtype.ext
    change (C.phi ((j) (U.tangent H)).val).val = (C.phi (e (Y.val.val,0)).val).val
    rw [show ((j) (U.tangent H)).val = H.val.val from U.tangent_eq H,C.diag,
      show C.coords H = Pi.single (L.index i) 1 from C.coords.apply_symm_apply _]
    have hy := h Y.val.val
    rw [C₁.diag,show C₁.coords Y = Pi.single i 1 from C₁.coords.apply_symm_apply _] at hy
    exact (L.coordinate_extension i).unique hy
  change (e.symm ((j) (U.tangent H))).2 = 0
  rw [hh,e.symm_apply_apply]

end ClassicalFPP.SectionEight.Retains
