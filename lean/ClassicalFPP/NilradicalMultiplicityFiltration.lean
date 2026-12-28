import ClassicalFPP.StableComoduleRestriction
import ClassicalFPP.NilradicalCohomologyFiltration
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.FilteredCohomologyDescent

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "F" => Q.nilradicalCochainFiltration hB X
local notation "E" => Q.nilradicalCochainEval hB X

/-- The cochains in the multiplicity space of a rational compact Levi representation. -/
abbrev nilradicalMultiplicityCochain (U : Type v) [AddCommGroup U] [Module ℂ U]
    [TauCeti.Comodule ℂ B U] (n : ℕ) :=
  letI := ((J).term n).coaction
  TauCeti.Comodule.Hom ℂ B U ((J).term n).V

local notation "M" => Q.nilradicalMultiplicityCochain hB X U

local instance nilradicalMultiplicityAddCommGroup (n : ℕ) : AddCommGroup (M n) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The differential on rational multiplicity cochains is postcomposition
with the nilradical coboundary. -/
def nilradicalMultiplicityDifferential (n : ℕ) : M n →ₗ[ℂ] M (n + 1) :=
  letI := ((J).term n).coaction
  letI := ((J).term (n + 1)).coaction
  postcompose (Representations.toComoduleHom ((J).intertwines n))

local notation "δ" => Q.nilradicalMultiplicityDifferential hB X (U := U)

/-- The multiplicity filtration consists of the maps whose images lie in the
corresponding filtration term of the nilradical complex. -/
def nilradicalMultiplicityFiltration (n p : ℕ) : Submodule ℂ (M n) := by
  let _ := ((J).term n).coaction
  exact
    { carrier := {f | ∀ x, f x ∈ F n p}
      zero_mem' := fun _ ↦ (F n p).zero_mem
      add_mem' := fun hf hg x ↦ (F n p).add_mem (hf x) (hg x)
      smul_mem' := fun t _ hf x ↦ (F n p).smul_mem t (hf x) }

local notation "FM" => Q.nilradicalMultiplicityFiltration hB X (U := U)

include hB X in
private theorem nilradicalMultiplicityFiltration_antitone (n : ℕ) :
    Antitone (FM n) := by
  let _ := ((J).term n).coaction
  intro p q hp f hf x
  exact transverseCochainFiltration_antitone _ n hp (hf x)

include hB X in
private theorem nilradicalMultiplicity_mem_filtration_zero (n : ℕ) (f : M n) :
    f ∈ FM n 0 := by
  let _ := ((J).term n).coaction
  intro v w h
  exact (Nat.not_lt_zero _ h).elim

include hB X in
private theorem nilradicalMultiplicityDifferential_square_zero (n : ℕ) :
    (δ (n + 1)).comp (δ n) = 0 := by
  let _ := ((J).term n).coaction
  let _ := ((J).term (n + 1)).coaction
  let _ := ((J).term (n + 2)).coaction
  apply LinearMap.ext
  intro f
  apply TauCeti.Comodule.Hom.ext
  intro v
  exact LinearMap.congr_fun ((J).square_zero n) (f v)

set_option maxHeartbeats 580000 in
/-- Exactness of the lower graded multiplicity terms allows a cochain to
be moved into the indicated filtration degree without changing its differential
or its class modulo coboundaries. -/
theorem exists_nilradicalMultiplicityRepresentative_in_filtration (n r : ℕ)
    (hex : ∀ p < r, ∀ f ∈ FM (n + 1) p, δ (n + 1) f ∈ FM (n + 2) (p + 1) →
      ∃ g, f - δ n g ∈ FM (n + 1) (p + 1))
    (f : M (n + 1)) (hf : δ (n + 1) f ∈ FM (n + 2) r) :
    ∃ g ∈ FM (n + 1) r, δ (n + 1) g = δ (n + 1) f ∧ f - g ∈ LinearMap.range (δ n) :=
  exists_cochain_in_filtration_of_quotient_exact (K := ℂ)
    (U := M n) (V := M (n + 1)) (W := M (n + 2)) (δ n) (δ (n + 1))
    (Q.nilradicalMultiplicityDifferential_square_zero hB X (U := U) n)
    (FM (n + 1)) (FM (n + 2)) (Q.nilradicalMultiplicityFiltration_antitone hB X (U := U) (n + 2))
    r hex f (Q.nilradicalMultiplicity_mem_filtration_zero hB X _ f) hf

set_option maxHeartbeats 1000000 in
/-- A rational multiplicity cocycle outside the image of the preceding
multiplicity differential gives a nonzero map to nilradical cohomology. -/
theorem exists_nonzero_nilradicalCohomologyMap [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (n : ℕ) (f : M (n + 1))
    (hf : δ (n + 1) f = 0) (hnb : f ∉ LinearMap.range (δ n)) :
    letI := ((J).cohomology (n + 1)).coaction
    ∃ m : TauCeti.Comodule.Hom ℂ B U ((J).cohomology (n + 1)).V, m.toLinearMap ≠ 0 := by
  let _ := ((J).term n).coaction
  let _ := ((J).term (n + 1)).coaction
  let _ := ((J).term (n + 2)).coaction
  let Z := (J).cycles (n + 1)
  letI := Z.asGK.coaction
  letI := ((J).cohomology (n + 1)).coaction
  let g := Z.codRestrictHom f
    (fun x ↦ show (J).d (n + 1) (f x) = 0 from DFunLike.congr_fun hf x)
  let C := (J).boundariesInCycles (n + 1)
  let _ := C.quotientGK.coaction
  let p := Representations.toComoduleHom C.projection_intertwines
  refine ⟨p.comp g, ?_⟩
  intro h
  let d := Representations.toComoduleHom ((J).intertwines n)
  let _ := d.range.instComodule
  let d' := d.codRestrict d.range d.mem_range_self
  have hd : Function.Surjective d' := by
    intro z
    obtain ⟨x, hx⟩ := TauCeti.Comodule.Hom.mem_range.mp z.property
    exact ⟨x, Subtype.ext hx⟩
  have hfg (x : U) : f x ∈ d.range := by
    have he : C.carrier.carrier.mkQ (g x) = 0 := LinearMap.congr_fun h x
    have hm : g x ∈ C.carrier := (Submodule.Quotient.mk_eq_zero _).mp he
    change g x ∈ ((J).boundariesInCycles (n + 1)).carrier at hm
    rw [Representations.Cochain.boundariesInCycles] at hm
    obtain ⟨y, hy⟩ := TauCeti.Comodule.Hom.mem_range.mp hm
    exact TauCeti.Comodule.Hom.mem_range.mpr ⟨y, congrArg Subtype.val hy⟩
  obtain ⟨w, hw⟩ := postcompose_surjective hred d' hd (f.codRestrict d.range hfg)
  apply hnb
  refine ⟨w, TauCeti.Comodule.Hom.ext fun x ↦ ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hw x)

set_option maxHeartbeats 1000000 in
/-- A nonzero filtered multiplicity cocycle survives if all lower graded
multiplicity terms are exact in the degree of a possible primitive and
the final filtration term in that degree is zero. -/
theorem exists_nonzero_nilradicalCohomologyMap_of_filteredCycle [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (n r : ℕ) (hr : n + 1 < r)
    (hex : ∀ p < r, ∀ g ∈ FM (n + 1) p, δ (n + 1) g ∈ FM (n + 2) (p + 1) →
      ∃ h, g - δ n h ∈ FM (n + 1) (p + 1))
    (f : M (n + 2)) (hf : f ≠ 0) (hdf : δ (n + 2) f = 0) (hF : f ∈ FM (n + 2) r) :
    letI := ((J).cohomology (n + 2)).coaction
    ∃ m : TauCeti.Comodule.Hom ℂ B U ((J).cohomology (n + 2)).V, m.toLinearMap ≠ 0 := by
  refine Q.exists_nonzero_nilradicalCohomologyMap hB X hred (n + 1) f hdf ?_
  rintro ⟨g, hgf⟩
  obtain ⟨g', hg', hδ, _⟩ :=
    Q.exists_nilradicalMultiplicityRepresentative_in_filtration hB X n r hex g (hgf.symm ▸ hF)
  let _ := ((J).term (n + 1)).coaction
  have hg'₀ : g' = 0 := by
    apply TauCeti.Comodule.Hom.ext
    intro x
    have hx : E (n + 1) (g' x) ∈ transverseCochainFiltration
        (P.k.comap Q.u.incl).toSubmodule (n + 1) r := hg' x
    rw [transverseCochainFiltration_eq_bot_of_gt _ hr, Submodule.mem_bot] at hx
    apply (E (n + 1)).injective
    exact hx.trans (map_zero _).symm
  apply hf
  exact hgf.symm.trans (hδ.symm.trans ((congrArg (fun g ↦ δ (n + 1) g) hg'₀).trans (map_zero _)))

end ClassicalFPP.ProperThetaStableParabolic
