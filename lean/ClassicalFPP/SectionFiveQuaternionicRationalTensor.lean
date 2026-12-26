import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible
import ClassicalFPP.SectionFiveMinusculeOccurrence

/-! A lowered highest-weight vector in the original rational defining tensor product. -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFive

/-- An equivalence on the second factor preserves highest-weight tensors. -/
theorem tensor_highestWeight_of_second_lieEquiv
    {g A B M : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup A] [Module ℂ A] [LieRingModule g A] [LieModule ℂ g A]
    [AddCommGroup B] [Module ℂ B] [LieRingModule g B] [LieModule ℂ g B]
    [AddCommGroup M] [Module ℂ M] [LieRingModule g M] [LieModule ℂ g M]
    (h p : LieSubalgebra ℂ g) (χ : Module.Dual ℂ h) (e : A ≃ₗ⁅ℂ,g⁆ B)
    (t : M ⊗[ℂ] A) (ht : IsHighestWeightVector h p χ t) :
    IsHighestWeightVector h p χ
      (TensorProduct.LieModule.map (LieModuleHom.id : M →ₗ⁅ℂ,g⁆ M) e.toLieModuleHom t) := by
  let f := TensorProduct.LieModule.map (LieModuleHom.id : M →ₗ⁅ℂ,g⁆ M) e.toLieModuleHom
  have hf : Function.Injective f :=
    (TensorProduct.congr (LinearEquiv.refl ℂ M) e.toLinearEquiv).injective
  refine ⟨fun hz ↦ ht.1 (hf (hz.trans f.map_zero.symm)),
    (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro H
    change ⁅(H : g), f t⁆ = χ H • f t
    exact (f.map_lie _ _).symm.trans
      ((congrArg f ((LieModule.mem_weightSpace _ _).mp ht.2.1 H)).trans (f.map_smul _ _))
  · intro X hX
    exact (f.map_lie _ _).symm.trans ((congrArg f (ht.2.2 X hX)).trans f.map_zero)

/-- A dominant lowering at content greater than one occurs as a highest weight
in the tensor product with the original rational defining representation. -/
theorem originalCompactType_lowering_tensor_highest
    {p q : ℕ} (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (α : Weight (p + 1)) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β)
    (v : Fin τ.dim → ℂ)
    (hv :
      letI := τ.action
      let d := (lieAction (Fin τ.dim → ℂ)).comp
        (quaternionicCompactDefiningLieEquiv (p + 1)).symm.toLieHom
      letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
        (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
      letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
        (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
      IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
        (minusculePositiveAlgebra p)
        (minusculeRowWeight (fun j ↦ (α j : ℂ))) v)
    (i : Fin (p + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    letI := τ.action
    let d := (lieAction (Fin τ.dim → ℂ)).comp
      (quaternionicCompactDefiningLieEquiv (p + 1)).symm.toLieHom
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1 + (p + 1)) → ℂ) :=
        LieRingModule.compLieHom _ (originalDefiningSymplecticLieHom (p + 1))
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1 + (p + 1)) → ℂ) :=
        LieModule.compLieHom _ (originalDefiningSymplecticLieHom (p + 1))
    ∃ t : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin (p + 1 + (p + 1)) → ℂ),
      IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
        (minusculePositiveAlgebra p)
        (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
          minusculeSignedWeight (Sum.inr i)) t := by
  intro d
  letI := τ.action
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
  letI : LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := originalCompactType_symplecticIrreducible (p + 1) τ
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1) ⊕ Fin (p + 1) → ℂ) :=
        LieRingModule.compLieHom _ minusculeDefiningLieHom
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1) ⊕ Fin (p + 1) → ℂ) :=
        LieModule.compLieHom _ minusculeDefiningLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1 + (p + 1)) → ℂ) :=
        LieRingModule.compLieHom _ (originalDefiningSymplecticLieHom (p + 1))
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1 + (p + 1)) → ℂ) :=
        LieModule.compLieHom _ (originalDefiningSymplecticLieHom (p + 1))
  obtain ⟨t, ht, _⟩ := lowering_minuscule_constituent_above_one α β hα hβ v hv i hshift hc
  let e := (originalDefiningBlockLieEquiv (p + 1)).symm
  exact ⟨TensorProduct.LieModule.map (LieModuleHom.id :
    (Fin τ.dim → ℂ) →ₗ⁅ℂ, LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ⁆
      (Fin τ.dim → ℂ)) e.toLieModuleHom t,
    tensor_highestWeight_of_second_lieEquiv _ _ _ e t ht⟩

end ClassicalFPP.SectionFive
