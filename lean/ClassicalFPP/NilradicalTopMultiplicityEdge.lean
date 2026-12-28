import ClassicalFPP.StableComoduleRestriction
import ClassicalFPP.NilradicalGradedSurvival

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "M" => Q.nilradicalMultiplicityCochain hB X U
local notation "d" => Q.nilradicalMultiplicityDifferential hB X (U := U)
local notation "F" => Q.nilradicalMultiplicityFiltration hB X (U := U)
local notation "K" => fun n ↦ LinearMap.ker (d n)
local notation "H" => fun n ↦
  letI := ((J).cohomology n).coaction
  Hom ℂ B U ((J).cohomology n).V

local instance (n : ℕ) : TauCeti.Comodule ℂ B ((J).term n).V := ((J).term n).coaction

local instance (n : ℕ) : TauCeti.Comodule ℂ B ((J).cohomology n).V := ((J).cohomology n).coaction

local instance (n : ℕ) : AddCommGroup (M n) := Module.addCommMonoidToAddCommGroup ℂ

local instance (n : ℕ) : AddCommGroup (H n) := Module.addCommMonoidToAddCommGroup ℂ

/-- The class of a rational multiplicity cocycle in nilradical cohomology. -/
def nilradicalMultiplicityCycleClass (n : ℕ) : ↥(K n) →ₗ[ℂ] H n := by
  letI := ((J).term n).coaction
  let Z := (J).cycles n
  letI := Z.asGK.coaction
  let C := (J).boundariesInCycles n
  letI := C.quotientGK.coaction
  let p := Representations.toComoduleHom C.projection_intertwines
  let F₀ (f : ↥(K n)) : Hom ℂ B U Z.asGK.V :=
    Z.codRestrictHom f.val (fun x ↦ DFunLike.congr_fun f.property x)
  exact
    { toFun := fun f ↦ p.comp (F₀ f)
      map_add' := fun f g ↦ Hom.comp_add p (F₀ f) (F₀ g)
      map_smul' := fun c f ↦ Hom.comp_smul c p (F₀ f) }

local notation "cl" => Q.nilradicalMultiplicityCycleClass hB X (U := U)

/-- At each vector, the class is the quotient of the corresponding cocycle. -/
theorem nilradicalMultiplicityCycleClass_apply (n : ℕ) (f : ↥(K n)) (v : U) :
    letI := ((J).cycles n).asGK.coaction
    (cl n f) v = ((J).boundariesInCycles n).carrier.carrier.mkQ
      ⟨f.val v, DFunLike.congr_fun f.property v⟩ := rfl

/-- Every rational map into nilradical cohomology lifts to rational cycles
when the compact Levi group is linearly reductive. -/
theorem nilradicalMultiplicityCycleClass_surjective [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (n : ℕ) : Function.Surjective (cl n) := by
  letI := ((J).term n).coaction
  let Z := (J).cycles n
  letI := Z.asGK.coaction
  let C := (J).boundariesInCycles n
  letI := C.quotientGK.coaction
  let p := Representations.toComoduleHom C.projection_intertwines
  let i := Representations.toComoduleHom Z.inclusion_intertwines
  intro h
  have hliftClass := postcompose_surjective hred p C.carrier.carrier.mkQ_surjective h
  obtain ⟨g, hg⟩ := hliftClass
  have hz : d n (i.comp g) = 0 := Hom.ext fun v ↦ (g v).property
  refine ⟨⟨i.comp g, hz⟩, Hom.ext fun v ↦ ?_⟩
  change p (g v) = h v
  exact DFunLike.congr_fun hg v

/-- A rational cocycle that is a multiplicity coboundary has zero class. -/
theorem nilradicalMultiplicityCycleClass_eq_zero_of_boundary
    (n : ℕ) (f : ↥(K (n + 1))) (g : M n) (hfg : f.val = d n g) :
    cl (n + 1) f = 0 := by
  letI := ((J).term n).coaction
  letI := ((J).term (n + 1)).coaction
  let Z := (J).cycles (n + 1)
  letI := Z.asGK.coaction
  let C := (J).boundariesInCycles (n + 1)
  letI := C.quotientGK.coaction
  apply Hom.ext
  intro v
  let z : Z.asGK.V := ⟨f.val v, DFunLike.congr_fun f.property v⟩
  change C.carrier.carrier.mkQ z = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change z ∈ C.carrier
  dsimp only [C, Representations.Cochain.boundariesInCycles]
  exact Hom.mem_range.mpr ⟨g v, Subtype.ext (DFunLike.congr_fun hfg v).symm⟩

private theorem nilradicalMultiplicityCycleClass_mem_range_of_eq_zero [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (n : ℕ) (f : ↥(K (n + 1))) (hf : cl (n + 1) f = 0) :
    f.val ∈ LinearMap.range (d n) := by
  letI := ((J).term n).coaction
  letI := ((J).term (n + 1)).coaction
  let Z := (J).cycles (n + 1)
  let C := (J).boundariesInCycles (n + 1)
  letI := Z.asGK.coaction
  letI := C.quotientGK.coaction
  let g := Z.codRestrictHom f.val (fun v ↦ DFunLike.congr_fun f.property v)
  let k := Representations.toComoduleHom ((J).intertwines n)
  letI := k.range.instComodule
  have hfg (v : U) : f.val v ∈ k.range := by
    have he := DFunLike.congr_fun hf v
    have hz : C.carrier.carrier.mkQ (g v) = 0 := he
    have hC : g v ∈ C.carrier := (Submodule.Quotient.mk_eq_zero _).mp hz
    have hb := ((J).mem_boundariesInCycles_iff (n + 1) (g v)).mp hC
    change f.val v ∈ LinearMap.range ((J).d n) at hb
    exact Hom.mem_range.mpr (LinearMap.mem_range.mp hb)
  let k' := k.codRestrict k.range k.mem_range_self
  have hk : Function.Surjective k' := by
    intro z
    have hvalueRange := Hom.mem_range.mp z.property
    obtain ⟨v, hv⟩ := hvalueRange
    exact ⟨v, Subtype.ext hv⟩
  have hliftRange := postcompose_surjective hred k' hk (f.val.codRestrict k.range hfg)
  obtain ⟨a, ha⟩ := hliftRange
  exact ⟨a, Hom.ext fun v ↦ congrArg Subtype.val (DFunLike.congr_fun ha v)⟩

/-- The same filtered cocycle class map is injective when all lower
transverse terms of the incoming degree are exact. -/
theorem nilradicalTopMultiplicityCycleClass_injective [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (n : ℕ)
    (hex : ∀ a r, a + r + 1 = n → Q.GradedNilradicalMultiplicityExact hB X hC U a r) :
    Function.Injective ((cl n).comp (Submodule.inclusion
      (inf_le_right : F n n ⊓ K n ≤ K n))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hclass : cl n ⟨f.val, f.property.2⟩ = 0 := hf
  cases n with
  | zero =>
    apply Subtype.ext
    apply Hom.ext
    intro v
    let z : ((J).cycles 0).asGK.V := ⟨f.val v, DFunLike.congr_fun f.property.2 v⟩
    let _ := ((J).cycles 0).asGK.coaction
    have he : ((J).boundariesInCycles 0).carrier.carrier.mkQ z = 0 :=
      DFunLike.congr_fun hclass v
    have hz : z ∈ (⊥ : Submodule ℂ ((J).cycles 0).asGK.V) :=
      (Submodule.Quotient.mk_eq_zero _).mp he
    have hz₀ : z = 0 := (Submodule.mem_bot ℂ).mp hz
    exact (congrArg ((J).cycles 0).inclusion hz₀).trans (map_zero _)
  | succ n =>
    apply Subtype.ext
    by_contra hn
    change f.val ≠ (0 : M (n + 1)) at hn
    exact (Q.topNilradicalMultiplicity_not_mem_boundary hB X hC n hred hex f.val hn
      f.property.1) (Q.nilradicalMultiplicityCycleClass_mem_range_of_eq_zero hB X hred n _ hclass)

/-- The bottom edge of the multiplicity filtration maps onto the
multiplicity in cohomology if the lower transverse terms are exact. -/
theorem nilradicalTopMultiplicityCycleClass_surjective [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (n : ℕ)
    (hex : ∀ a r, a + r = n → r < n → Q.GradedNilradicalMultiplicityExact hB X hC U a r) :
    Function.Surjective ((cl n).comp (Submodule.inclusion
      (inf_le_right : F n n ⊓ K n ≤ K n))) := by
  intro h
  have hclassRep := Q.nilradicalMultiplicityCycleClass_surjective hB X hred n h
  obtain ⟨f, hf⟩ := hclassRep
  cases n with
  | zero =>
    have hF : f.val ∈ F 0 0 := fun _ _ hw ↦ (Nat.not_lt_zero _ hw).elim
    exact ⟨⟨f.val, hF, f.property⟩, hf⟩
  | succ n =>
    have htopRep :=
      Q.exists_nilradicalMultiplicityRepresentative_in_top_of_gradedExactness hB X hC hred n
        hex f.val f.property
    obtain ⟨g, hg, hd, hfg⟩ := htopRep
    let g' : ↥(K (n + 1)) := ⟨g, hd⟩
    obtain ⟨b, hb⟩ := hfg
    have hclass : cl (n + 1) f - cl (n + 1) g' = 0 := by
      exact (map_sub (cl (n + 1)) f g').symm.trans
        (Q.nilradicalMultiplicityCycleClass_eq_zero_of_boundary hB X n (f - g') b hb.symm)
    exact ⟨⟨g, hg, hd⟩, (sub_eq_zero.mp hclass).symm.trans hf⟩

end ClassicalFPP.ProperThetaStableParabolic
