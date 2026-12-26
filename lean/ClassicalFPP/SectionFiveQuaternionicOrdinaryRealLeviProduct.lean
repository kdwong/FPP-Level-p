import ClassicalFPP.SectionFiveQuaternionicOrdinaryRealFormCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryProductReality
import ClassicalFPP.SectionFiveQuaternionicLineGeneralLinear
import ClassicalFPP.SectionFiveQuaternionicMatrixRange

/-! The full original ordinary real Levi as the product of quaternionic lines and the compact residual group. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped Quaternion
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
private local instance : LinearOrder (Fin (s + m) ⊕ Fin s) :=
  inferInstanceAs (LinearOrder (Fin (s + m) ⊕ₗ Fin s))
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "I" => Fin 1 ⊕ Fin 1
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "C" => Matrix.symplecticGroup (Fin m) ℂ × (Fin s → Matrix.GeneralLinearGroup I ℂ)
local notation "Q" => quaternionicOrdinaryComplexLeviProductEquiv s m

/-- The exact real-form restriction of the Section 4 complex Levi product. -/
theorem quaternionicOrdinaryComplexLeviProductEquiv_real_iff
    (d : Fin s → ℝ) (hd : ∀ i, 0 < d i) (hinj : Function.Injective d)
    (A : Matrix.symplecticGroup (Fin m) ℂ) (g : Fin s → Matrix.GeneralLinearGroup I ℂ) :
    ((Q d hd hinj) (A, g)).val ∈ quaternionicSymplecticMatrixGroup ε ↔
      A.val ∈ Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ ∧
        ∀ i, (g i).val * Matrix.J (Fin 1) ℂ =
          Matrix.J (Fin 1) ℂ * (g i).val.map (starRingEnd ℂ) := by
  rw [quaternionicOrdinaryProductBlockCoordinates_real_iff s m ((Q d hd hinj) (A, g)).val]
  change (quaternionicOrdinaryProductBlockCoordinates s m ((Q d hd hinj) (A, g)).val.val).conjTranspose *
    quaternionicOrdinaryProductSignatureForm s m *
      quaternionicOrdinaryProductBlockCoordinates s m ((Q d hd hinj) (A, g)).val.val =
        quaternionicOrdinaryProductSignatureForm s m ↔ _
  rw [quaternionicOrdinaryComplexLeviProductEquiv_matrix]
  exact quaternionicOrdinaryProductMatrix_preserves_iff s m A g

private def lineProductHom : (Fin s → ℍˣ) →* (Fin s → Matrix.GeneralLinearGroup I ℂ) where
  toFun q i := quaternionicLineGeneralLinear (q i)
  map_one' := funext fun i ↦ map_one quaternionicLineGeneralLinear
  map_mul' q r := funext fun i ↦ map_mul quaternionicLineGeneralLinear (q i) (r i)

private def realProductHom : (endQuaternionUnitaryGroup m × (Fin s → ℍˣ)) →* C :=
  (endQuaternionSymplecticHom m).prodMap (lineProductHom s)

private theorem realProductHom_injective : Function.Injective (realProductHom s m) := by
  intro x y h
  apply Prod.ext
  · exact endQuaternionMatrix_injective (congrArg (fun z : C ↦ z.1.val) h)
  · funext i
    exact quaternionicLineGeneralLinear_injective (congrArg (fun z : C ↦ z.2 i) h)

private theorem realProductHom_range_iff (z : C) :
    z ∈ (realProductHom s m).range ↔
      z.1.val ∈ Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ ∧
        ∀ i, (z.2 i).val * Matrix.J (Fin 1) ℂ =
          Matrix.J (Fin 1) ℂ * (z.2 i).val.map (starRingEnd ℂ) := by
  constructor
  · rintro ⟨⟨A, q⟩, rfl⟩
    exact ⟨endQuaternionMatrix_mem_unitary A,
      fun i ↦ (quaternionicLineGeneralLinear_range_iff _).mpr ⟨q i, rfl⟩⟩
  · rintro ⟨hA, hg⟩
    obtain ⟨A, hA⟩ := (mem_endQuaternionSymplectic_range_iff z.1).mpr hA
    choose q hq using fun i ↦ (quaternionicLineGeneralLinear_range_iff (z.2 i)).mp (hg i)
    exact ⟨(A, q), Prod.ext hA (funext hq)⟩

/-- The full centralizer of the original split element in the original
quaternionic signature group. Its ambient matrices and both defining
conditions are retained. -/
def quaternionicOrdinaryRealLeviGroup (d : Fin s → ℝ) :
    Subgroup (Matrix.symplecticGroup O ℂ) :=
  quaternionicOrdinaryComplexLeviGroup s m d ⊓ quaternionicSymplecticMatrixGroup ε

theorem quaternionicOrdinaryRealLeviGroup_mem_iff (d : Fin s → ℝ)
    (g : Matrix.symplecticGroup O ℂ) :
    g ∈ quaternionicOrdinaryRealLeviGroup s m d ↔
      Commute g.val (quaternionicResidualSplitElement s m d).val.val ∧
        g ∈ quaternionicSymplecticMatrixGroup ε := by
  exact and_congr (quaternionicOrdinaryComplexLeviGroup_mem_iff s m d g) Iff.rfl

/-- The prescribed defining product homomorphism into the original real
ordinary Levi, using the native residual compact group and all quaternionic units. -/
def quaternionicOrdinaryRealLeviHom (d : Fin s → ℝ)
    (hd : ∀ i, 0 < d i) (hinj : Function.Injective d) :
    (endQuaternionUnitaryGroup m × (Fin s → ℍˣ)) →*
      quaternionicOrdinaryRealLeviGroup s m d :=
  (((quaternionicOrdinaryComplexLeviGroup s m d).subtype).comp
    (((Q d hd hinj).toMonoidHom).comp (realProductHom s m))).codRestrict
      (quaternionicOrdinaryRealLeviGroup s m d) (fun x ↦
      ⟨((Q d hd hinj) (realProductHom s m x)).property,
        (quaternionicOrdinaryComplexLeviProductEquiv_real_iff s m d hd hinj
          (realProductHom s m x).1 (realProductHom s m x).2).mpr
          ((realProductHom_range_iff s m (realProductHom s m x)).mp ⟨x, rfl⟩)⟩)

private theorem realLeviHom_injective (d : Fin s → ℝ)
    (hd : ∀ i, 0 < d i) (hinj : Function.Injective d) :
    Function.Injective (quaternionicOrdinaryRealLeviHom s m d hd hinj) := by
  intro x y h
  have hv : ((Q d hd hinj) (realProductHom s m x)).val =
      ((Q d hd hinj) (realProductHom s m y)).val :=
    congrArg (fun z : quaternionicOrdinaryRealLeviGroup s m d ↦ z.val) h
  exact realProductHom_injective s m ((Q d hd hinj).injective (Subtype.ext hv))

private theorem realLeviHom_surjective (d : Fin s → ℝ)
    (hd : ∀ i, 0 < d i) (hinj : Function.Injective d) :
    Function.Surjective (quaternionicOrdinaryRealLeviHom s m d hd hinj) := by
  intro g
  let c : quaternionicOrdinaryComplexLeviGroup s m d := ⟨g.val, g.property.1⟩
  let z : C := (Q d hd hinj).symm c
  have hz : ((Q d hd hinj) z).val ∈ quaternionicSymplecticMatrixGroup ε := by
    rw [(Q d hd hinj).apply_symm_apply]
    exact g.property.2
  have hr : z ∈ (realProductHom s m).range :=
    (realProductHom_range_iff s m z).mpr
      ((quaternionicOrdinaryComplexLeviProductEquiv_real_iff s m d hd hinj z.1 z.2).mp hz)
  obtain ⟨x, hx⟩ := hr
  refine ⟨x, ?_⟩
  apply Subtype.ext
  change ((Q d hd hinj) (realProductHom s m x)).val = g.val
  rw [hx]
  exact congrArg Subtype.val ((Q d hd hinj).apply_symm_apply c)

/-- The complete original ordinary real Levi is the product
$\operatorname{Sp}(m)\times(\mathbb H^\times)^s$, with the defining
homomorphism supplied above. Empty residual and line factors are included. -/
def quaternionicOrdinaryRealLeviProductEquiv (d : Fin s → ℝ)
    (hd : ∀ i, 0 < d i) (hinj : Function.Injective d) :
    (endQuaternionUnitaryGroup m × (Fin s → ℍˣ)) ≃*
      quaternionicOrdinaryRealLeviGroup s m d :=
  MulEquiv.ofBijective (quaternionicOrdinaryRealLeviHom s m d hd hinj)
    ⟨realLeviHom_injective s m d hd hinj, realLeviHom_surjective s m d hd hinj⟩

end ClassicalFPP.SectionFive
