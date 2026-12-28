import ClassicalFPP.StableComoduleRestriction
import ClassicalFPP.TopNilradicalCohomology
import ClassicalFPP.GradedNilradicalPrimitive
import ClassicalFPP.NilradicalMultiplicityFiltration
import ClassicalFPP.FilteredFiniteCohomology
import ClassicalFPP.PairMultiplicityCohomology

noncomputable section

open TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v
variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "E" => Q.nilradicalCochainEval hB X
local notation "F" => Q.nilradicalCochainFiltration hB X
local notation "S" => Q.nilradicalCochainFiltrationSubcomodule hB X hC
local notation "M" => Q.nilradicalMultiplicityCochain hB X U
local notation "FM" => Q.nilradicalMultiplicityFiltration hB X (U := U)
local notation "δ" => Q.nilradicalMultiplicityDifferential hB X (U := U)
local notation "cG" => Q.gradedNilradicalCochainCoaction hB X hC
local notation "s" => Q.transverseRadicalSection
local notation "mix" => mixedCochainRestriction (V := X.V) (N).incl.toLinearMap (s)
local notation "diff" => Q.gradedNilradicalDifferential hB X hC

local instance (n : ℕ) : AddCommGroup (M n) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The rational multiplicity cochains of the compact nilradical in fixed
transverse degree. -/
abbrev gradedNilradicalMultiplicity (U : Type v) [AddCommGroup U] [Module ℂ U]
    [TauCeti.Comodule ℂ B U] (a r : ℕ) :=
  letI := cG a r
  Hom ℂ B U (Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) a)

local notation "G" => Q.gradedNilradicalMultiplicity hB X hC U

local instance (a r : ℕ) : AddCommGroup (G a r) :=
  Module.addCommMonoidToAddCommGroup ℂ

def gradedMultiplicityDifferential (a r : ℕ) : G a r →ₗ[ℂ] G (a + 1) r := by
  let _ := cG a r
  let _ := cG (a + 1) r
  exact postcompose (diff a r)

local notation "dG" => Q.gradedMultiplicityDifferential hB X hC (U := U)

/-- Incoming differential in a transverse degree, zero in compact degree zero. -/
def gradedMultiplicityIncoming (r : ℕ) : (a : ℕ) → G (a - 1) r →ₗ[ℂ] G a r
  | 0 => 0
  | a + 1 => (dG) a r

/-- Exactness in compact cochain degree with the transverse degree fixed.
In compact degree zero this asserts that the kernel of the first differential vanishes. -/
def GradedNilradicalMultiplicityExact (W : Type v) [AddCommGroup W] [Module ℂ W]
    [TauCeti.Comodule ℂ B W] (a r : ℕ) : Prop :=
  let d := Q.gradedMultiplicityDifferential hB X hC (U := W)
  match a with
  | 0 => Function.Injective (d 0 r)
  | a + 1 => LinearMap.ker (d (a + 1) r) ≤ LinearMap.range (d a r)

private def gradedRestriction (a r : ℕ) (f : M (a + r)) (hf : f ∈ FM (a + r) r) : G a r := by
  let _ := ((J).term (a + r)).coaction
  let _ := (S (a + r) r).instComodule
  let _ := cG a r
  exact (Q.nilradicalGradeProjection hB X hC (s) Q.transverseRadicalSection_mkQ a r).comp
    (f.codRestrict (S (a + r) r) hf)

private theorem gradedRestriction_closed (a r : ℕ) (f : M (a + r))
    (hf : f ∈ FM (a + r) r) (hd : δ (a + r) f ∈ FM (a + r + 1) (r + 1)) :
    (dG) a r (Q.gradedRestriction hB X hC a r f hf) = 0 := by
  let _ := ((J).term (a + r)).coaction
  let _ := ((J).term (a + r + 1)).coaction
  let _ := cG a r
  let _ := cG (a + 1) r
  apply Hom.ext
  intro v
  change diff a r (mix a r (E (a + r) (f v))) = 0
  have heq := Q.nilradicalDifferential_mixedRestriction hB X (s) Q.transverseRadicalSection_mkQ
    a r (hf v)
  change mix (a + 1) r ((E (a + r + 1) ((J).d (a + r) (f v))).domDomCongr
    (finCongr (Nat.add_right_comm a 1 r).symm)) = diff a r (mix a r (E (a + r) (f v))) at heq
  rw [← heq]
  let e : Cochain Q.u X.V (a + r + 1) ≃ₗ[ℂ] Cochain Q.u X.V (a + 1 + r) :=
    AlternatingMap.domDomCongrₗ ℂ (finCongr (Nat.add_right_comm a 1 r).symm)
  let z := (E (a + 1 + r)).symm (e (E (a + r + 1) ((J).d (a + r) (f v))))
  have he := (E (a + 1 + r)).apply_symm_apply (e (E (a + r + 1) ((J).d (a + r) (f v))))
  have hz : z ∈ F (a + 1 + r) (r + 1) := by
    change E (a + 1 + r) z ∈ transverseCochainFiltration (N).toSubmodule (a + 1 + r) (r + 1)
    rw [he]
    exact domDomCongr_mem_transverseCochainFiltration (N).toSubmodule _ (hd v)
  have hzf : z ∈ F (a + 1 + r) r :=
    transverseCochainFiltration_antitone _ _ (Nat.le_succ _) hz
  have hzero := (Q.nilradicalMixedRestriction_eq_zero_iff hB X (s)
    Q.transverseRadicalSection_mkQ (a + 1) r hzf).mpr hz
  change mix (a + 1) r (E (a + 1 + r) z) = 0 at hzero
  rw [he] at hzero
  exact hzero

private theorem first_filtration_step_of_projection_zero (r : ℕ)
    (f : M (0 + r)) (hf : f ∈ FM (0 + r) r)
    (hz : Q.gradedRestriction hB X hC 0 r f hf = 0) : f ∈ FM (0 + r) (r + 1) := by
  let _ := ((J).term (0 + r)).coaction
  let _ := cG 0 r
  intro v
  apply (Q.nilradicalMixedRestriction_eq_zero_iff hB X (s) Q.transverseRadicalSection_mkQ
    0 r (hf v)).mp
  exact DFunLike.congr_fun hz v

private theorem first_filtration_step (r : ℕ)
    (hex : Q.GradedNilradicalMultiplicityExact hB X hC U 0 r)
    (f : M (0 + r)) (hf : f ∈ FM (0 + r) r) (hd : δ (0 + r) f ∈ FM (0 + r + 1) (r + 1)) :
    f ∈ FM (0 + r) (r + 1) := by
  have he : (dG) 0 r (Q.gradedRestriction hB X hC 0 r f hf) = 0 :=
    Q.gradedRestriction_closed hB X hC 0 r f hf hd
  change Function.Injective ((dG) 0 r) at hex
  exact Q.first_filtration_step_of_projection_zero hB X hC r f hf
    (hex (he.trans ((dG) 0 r).map_zero.symm))


private theorem nilradicalCochainEval_cast (m n : ℕ) (h : m = n) (f : M m) (v : U) :
    let _ := ((J).term m).coaction
    let _ := ((J).term n).coaction
    E n ((h ▸ f : M n) v) = (E m (f v)).domDomCongr (finCongr h) := by
  subst n
  simp

private theorem cast_mem_filtration (m n r : ℕ) (h : m = n) (f : M m)
    (hf : f ∈ FM m r) : (h ▸ f : M n) ∈ FM n r := by
  subst n
  exact hf

private theorem cast_d_mem_filtration (m n r : ℕ) (h : m = n) (f : M m)
    (hf : δ m f ∈ FM (m + 1) r) : δ n (h ▸ f : M n) ∈ FM (n + 1) r := by
  subst n
  exact hf

private theorem cast_back (m n : ℕ) (h : m = n) (f : M m) :
    (h.symm ▸ (h ▸ f : M n) : M m) = f := by
  subst n
  rfl

set_option maxHeartbeats 1400000 in
private theorem positive_filtration_step_of_projection_boundary [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (a r : ℕ)
    (f : M (a + r + 1)) (hf : f ∈ FM (a + r + 1) r)
    (f' : M (a + 1 + r)) (hf' : f' ∈ FM (a + 1 + r) r)
    (hcast : ((Nat.add_right_comm a r 1) ▸ f : M (a + 1 + r)) = f')
    (hb : Q.gradedRestriction hB X hC (a + 1) r f' hf' ∈ ((dG) a r).range) :
    ∃ b : M (a + r), f - δ (a + r) b ∈ FM (a + r + 1) (r + 1) := by
  have hindex : a + r + 1 = a + 1 + r := Nat.add_right_comm a r 1
  obtain ⟨b, he⟩ := LinearMap.mem_range.mp hb
  let _ := ((J).term (a + r + 1)).coaction
  let _ := ((J).term (a + 1 + r)).coaction
  let _ := cG a r
  let _ := cG (a + 1) r
  have hmix (v : U) :
      mix (a + 1) r ((E (a + r + 1) (f v)).domDomCongr
        (finCongr (Nat.add_right_comm a 1 r).symm)) = diff a r (b v) := by
    have hboundary : diff a r (b v) = mix (a + 1) r (E (a + 1 + r) (f' v)) :=
      DFunLike.congr_fun he v
    have hvalue : E (a + 1 + r) (f' v) = (E (a + r + 1) (f v)).domDomCongr
        (finCongr (Nat.add_right_comm a 1 r).symm) :=
      (congrArg (fun g : M (a + 1 + r) ↦ E (a + 1 + r) (g v)) hcast).symm.trans
        (Q.nilradicalCochainEval_cast hB X _ _ hindex f v)
    exact (congrArg (mix (a + 1) r) hvalue).symm.trans hboundary.symm
  obtain ⟨g, _, hg⟩ := Q.exists_lift_of_gradedNilradicalPrimitive hC hB X hred a r f hf b hmix
  refine ⟨g, fun v ↦ ?_⟩
  let _ := ((J).term (a + r)).coaction
  change (f - δ (a + r) g) v ∈ F (a + r + 1) (r + 1)
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  change f v + (- (1 : ℂ)) • (J).d (a + r) (g v) ∈ F (a + r + 1) (r + 1)
  rw [neg_one_smul, ← sub_eq_add_neg]
  exact hg v

private theorem positive_filtration_step [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (a r : ℕ)
    (hex : Q.GradedNilradicalMultiplicityExact hB X hC U (a + 1) r)
    (f : M (a + r + 1)) (hf : f ∈ FM (a + r + 1) r)
    (hd : δ (a + r + 1) f ∈ FM (a + r + 2) (r + 1)) :
    ∃ b : M (a + r), f - δ (a + r) b ∈ FM (a + r + 1) (r + 1) := by
  have hindex : a + r + 1 = a + 1 + r := Nat.add_right_comm a r 1
  let f' : M (a + 1 + r) := hindex ▸ f
  have hf' : f' ∈ FM (a + 1 + r) r :=
    Q.cast_mem_filtration hB X _ _ r hindex f hf
  have hd' := Q.cast_d_mem_filtration hB X _ _ (r + 1) hindex f hd
  exact Q.positive_filtration_step_of_projection_boundary hB X hC hred a r f hf f' hf' rfl
    (hex (Q.gradedRestriction_closed hB X hC (a + 1) r f' hf' hd'))


private theorem exists_nonzero_cohomologyMap_zero (f : M 0) (hf : f ≠ 0) (hd : δ 0 f = 0) :
    let _ := ((J).cohomology 0).coaction
    ∃ g : Hom ℂ B U ((J).cohomology 0).V, g.toLinearMap ≠ 0 := by
  let _ := ((J).term 0).coaction
  let Z := (J).cycles 0
  let _ := Z.asGK.coaction
  let C := (J).boundariesInCycles 0
  let _ := C.quotientGK.coaction
  let g : Hom ℂ B U Z.asGK.V :=
    Z.codRestrictHom f (fun v ↦ show (J).d 0 (f v) = 0 from DFunLike.congr_fun hd v)
  let p := Representations.toComoduleHom C.projection_intertwines
  refine ⟨p.comp g, fun hh ↦ hf (Hom.ext fun v ↦ ?_)⟩
  have he : C.carrier.carrier.mkQ (g v) = 0 := LinearMap.congr_fun hh v
  have hz : g v ∈ (⊥ : Submodule ℂ Z.asGK.V) :=
    (Submodule.Quotient.mk_eq_zero _).mp he
  exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hz)

private theorem multiplicity_filtration_above (n p : ℕ) (hp : n < p) (f : M n)
    (hf : f ∈ FM n p) : f = 0 := by
  let _ := ((J).term n).coaction
  apply Hom.ext
  intro v
  have hh : E n (f v) ∈ transverseCochainFiltration (N).toSubmodule n p := hf v
  rw [transverseCochainFiltration_eq_bot_of_gt _ hp, Submodule.mem_bot] at hh
  exact (E n).injective (hh.trans (map_zero _).symm)

set_option maxHeartbeats 1300000 in
/-- The highest transverse filtration contains no nonzero incoming
multiplicity coboundary when all lower incoming terms are exact. -/
theorem topNilradicalMultiplicity_not_mem_boundary [FiniteDimensional ℂ U]
    (n : ℕ) (hred : IsLinearlyReductive.{u} B)
    (hex : ∀ a r, a + r + 1 = n + 1 → Q.GradedNilradicalMultiplicityExact hB X hC U a r)
    (f : M (n + 1)) (hf : f ≠ 0) (hF : f ∈ FM (n + 1) (n + 1)) :
    f ∉ LinearMap.range (δ n) := by
  rintro ⟨g, hg⟩
  have hp (r : ℕ) (hr : r ≤ n + 1) : ∃ k ∈ FM n r, δ n k = f := by
    induction r with
    | zero =>
      exact ⟨g, fun _ _ hw ↦ (Nat.not_lt_zero _ hw).elim, hg⟩
    | succ r ih =>
      obtain ⟨k, hk, hδ⟩ := ih (Nat.le_of_succ_le hr)
      have hnext : δ n k ∈ FM (n + 1) (r + 1) := fun v ↦
        transverseCochainFiltration_antitone _ _ hr ((hδ.symm ▸ hF) v)
      by_cases he : n = r
      · subst r
        have hi : n = 0 + n := (Nat.zero_add n).symm
        let k' : M (0 + n) := hi ▸ k
        have hk' := Q.cast_mem_filtration hB X n (0 + n) n hi k hk
        have hn' := Q.cast_d_mem_filtration hB X n (0 + n) (n + 1) hi k hnext
        have he := Q.first_filtration_step hB X hC n (hex 0 n (by omega)) k' hk' hn'
        have hback := Q.cast_back hB X n (0 + n) hi k
        exact ⟨k, hback ▸ Q.cast_mem_filtration hB X (0 + n) n (n + 1) hi.symm k' he, hδ⟩
      · obtain ⟨a, rfl⟩ : ∃ a, n = a + r + 1 := ⟨n - r - 1, by omega⟩
        have hx := hex (a + 1) r (by omega)
        obtain ⟨b, hb⟩ := Q.positive_filtration_step hB X hC hred a r hx k hk hnext
        refine ⟨k - δ (a + r) b, hb, ?_⟩
        let _ := ((J).term (a + r)).coaction
        let _ := ((J).term (a + r + 1)).coaction
        let _ := ((J).term (a + r + 2)).coaction
        have hzero : δ (a + r + 1) (δ (a + r) b) = 0 := by
          apply Hom.ext
          intro v
          exact LinearMap.congr_fun ((J).square_zero (a + r)) (b v)
        rw [map_sub, hzero, sub_zero, hδ]
  obtain ⟨k, hk, hδ⟩ := hp (n + 1) le_rfl
  have hz := Q.multiplicity_filtration_above hB X n (n + 1) (Nat.lt_succ_self n) k hk
  exact hf (hδ.symm.trans (hz ▸ (δ n).map_zero))

set_option maxHeartbeats 1300000 in
/-- Exactness of the compact nilradical multiplicity cochains in total
degree one below the cocycle degree excludes every incoming coboundary. -/
theorem exists_nonzero_nilradicalCohomologyMap_of_gradedExactness [FiniteDimensional ℂ U]
    (n : ℕ) (hred : 0 < n → IsLinearlyReductive.{u} B)
    (hex : ∀ a r, a + r + 1 = n → Q.GradedNilradicalMultiplicityExact hB X hC U a r)
    (f : M n) (hf : f ≠ 0) (hdf : δ n f = 0) (hF : f ∈ FM n n) :
    let _ := ((J).cohomology n).coaction
    ∃ m : Hom ℂ B U ((J).cohomology n).V, m.toLinearMap ≠ 0 := by
  cases n with
  | zero => exact Q.exists_nonzero_cohomologyMap_zero hB X f hf hdf
  | succ n =>
    apply Q.exists_nonzero_nilradicalCohomologyMap hB X (hred (Nat.succ_pos n)) n f hdf
    exact Q.topNilradicalMultiplicity_not_mem_boundary hB X hC n (hred (Nat.succ_pos n)) hex f hf hF


/-- If the lower transverse degrees are exact in the cocycle degree,
every multiplicity class has a representative in the top filtration
of that degree. -/
theorem exists_nilradicalMultiplicityRepresentative_in_top_of_gradedExactness
    [FiniteDimensional ℂ U] (hred : IsLinearlyReductive.{u} B) (n : ℕ)
    (hex : ∀ a r, a + r = n + 1 → r < n + 1 →
      Q.GradedNilradicalMultiplicityExact hB X hC U a r)
    (f : M (n + 1)) (hf : δ (n + 1) f = 0) :
    ∃ g ∈ FM (n + 1) (n + 1), δ (n + 1) g = 0 ∧
      f - g ∈ LinearMap.range (δ n) := by
  have hstep (r : ℕ) (hr : r < n + 1) (v : M (n + 1))
      (hv : v ∈ FM (n + 1) r) (hd : δ (n + 1) v ∈ FM (n + 2) (r + 1)) :
      ∃ w, v - δ n w ∈ FM (n + 1) (r + 1) := by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + r := ⟨n - r, by omega⟩
    exact Q.positive_filtration_step hB X hC hred a r
      (hex (a + 1) r (by omega) hr) v hv hd
  obtain ⟨g, hg, hd, hclass⟩ :=
    Q.exists_nilradicalMultiplicityRepresentative_in_filtration hB X n (n + 1)
      hstep f (hf.symm ▸ (FM (n + 2) (n + 1)).zero_mem)
  exact ⟨g, hg, hd.trans hf, hclass⟩

/-- The incoming differential of the full nilradical multiplicity
complex, zero in total degree zero. -/
def nilradicalMultiplicityIncoming (n : ℕ) : M (n - 1) →ₗ[ℂ] M n :=
  letI := ((J).term (n - 1)).coaction
  letI := ((J).term n).coaction
  postcompose (Representations.toComoduleHom (Representations.morphism_intertwines ((J).incoming n)))

local notation "bM" => Q.nilradicalMultiplicityIncoming hB X (U := U)
local notation "GC" => fun n r ↦ gradedCycles (δ n) (FM n) (FM (n + 1)) r

private def matchedGradedCycle (a r n : ℕ) (h : a + r = n) :
    GC n r →ₗ[ℂ] ((dG) a r).ker := by
  subst n
  letI := ((J).term (a + r)).coaction
  letI := cG a r
  letI := (S (a + r) r).instComodule
  let p := Q.nilradicalGradeProjection hB X hC (s) Q.transverseRadicalSection_mkQ a r
  let m : GC (a + r) r →ₗ[ℂ] G a r :=
    { toFun := fun z ↦ Q.gradedRestriction hB X hC a r z.val z.property.1
      map_add' := fun z w ↦ Hom.ext fun v ↦
        p.toLinearMap.map_add ⟨z.val v, z.property.1 v⟩ ⟨w.val v, w.property.1 v⟩
      map_smul' := fun c z ↦ Hom.ext fun v ↦
        p.toLinearMap.map_smul c ⟨z.val v, z.property.1 v⟩ }
  exact m.codRestrict _ (fun z ↦
    Q.gradedRestriction_closed hB X hC a r z.val z.property.1 z.property.2)

local notation "R₀" => Q.matchedGradedCycle hB X hC (U := U)

private theorem matchedGradedCycle_val (a r : ℕ) (z : GC (a + r) r) :
    (R₀ a r (a + r) rfl z).val = Q.gradedRestriction hB X hC a r z.val z.property.1 := rfl

private theorem cast_sub_incoming (m n : ℕ) (h : m + 1 = n) (f : M (m + 1)) (u : M m) :
    (h ▸ (f - δ m u) : M n) = (h ▸ f : M n) -
      bM n ((show m = n - 1 by omega) ▸ u) := by
  subst n
  rfl

private theorem matchedGradedCycle_boundary_correction [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (a r n : ℕ) (h : a + r = n) (z : GC n r)
    (hz : (R₀ a r n h z).val ∈ (Q.gradedMultiplicityIncoming hB X hC (U := U) r a).range) :
    ∃ u : M (n - 1), z.val - bM n u ∈ FM n (r + 1) := by
  subst n
  cases a with
  | zero =>
      have hz₀ : Q.gradedRestriction hB X hC 0 r z.val z.property.1 = 0 := by
        obtain ⟨w, hf⟩ := LinearMap.mem_range.mp hz
        have hw : Q.gradedMultiplicityIncoming hB X hC (U := U) r 0 w = 0 :=
          LinearMap.zero_apply w
        exact (Q.matchedGradedCycle_val hB X hC 0 r z).symm.trans (hf.symm.trans hw)
      exact ⟨0, by
        rw [map_zero, sub_zero]
        exact Q.first_filtration_step_of_projection_zero hB X hC r z.val z.property.1 hz₀⟩
  | succ a =>
      have hi : a + r + 1 = a + 1 + r := Nat.add_right_comm a r 1
      let f : M (a + r + 1) := hi.symm ▸ z.val
      have hf := Q.cast_mem_filtration hB X _ _ r hi.symm z.val z.property.1
      have he : (hi ▸ f : M (a + 1 + r)) = z.val :=
        Q.cast_back hB X _ _ hi.symm z.val
      have hz' : Q.gradedRestriction hB X hC (a + 1) r z.val z.property.1 ∈ ((dG) a r).range :=
        (Q.matchedGradedCycle_val hB X hC (a + 1) r z) ▸ hz
      obtain ⟨u, hu⟩ := Q.positive_filtration_step_of_projection_boundary
        hB X hC hred a r f hf z.val z.property.1 he hz'
      refine ⟨(show a + r = a + 1 + r - 1 by omega) ▸ u, ?_⟩
      have hh := Q.cast_mem_filtration hB X _ _ (r + 1) hi (f - δ (a + r) u) hu
      rw [Q.cast_sub_incoming hB X (a + r) (a + 1 + r) hi f u, he] at hh
      exact hh

set_option maxHeartbeats 1800000 in
/-- Finiteness in each transverse degree gives finite multiplicities in
the cohomology of the full nilradical complex. -/
theorem finite_nilradicalCohomologyMultiplicity_of_graded [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{u} B) (n : ℕ)
    (hfinite : ∀ a r, a + r = n → Module.Finite ℂ
      (linearCohomology (Q.gradedMultiplicityIncoming hB X hC (U := U) r a) ((dG) a r))) :
    letI := ((J).cohomology n).coaction
    Module.Finite ℂ (Hom ℂ B U ((J).cohomology n).V) := by
  classical
  letI := ((J).term (n - 1)).coaction
  letI := ((J).term n).coaction
  letI := ((J).term (n + 1)).coaction
  letI := ((J).cohomology n).coaction
  have hzero : (δ n).comp (bM n) = 0 := by
    cases n with
    | zero =>
        apply LinearMap.ext
        intro f
        exact Hom.ext fun u ↦ by change (J).d 0 0 = 0; exact map_zero _
    | succ n =>
        apply LinearMap.ext
        intro f
        exact Hom.ext fun u ↦ LinearMap.congr_fun ((J).square_zero n) (f u)
  have ht : FM n 0 = ⊤ := by
    apply top_unique
    intro f _
    intro u v hv
    exact (Nat.not_lt_zero _ hv).elim
  have hb : FM n (n + 1) = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    exact (Submodule.mem_bot ℂ).mpr
      (Q.multiplicity_filtration_above hB X n (n + 1) (Nat.lt_succ_self n) f hf)
  let Bdry (r : ℕ) := (Q.gradedMultiplicityIncoming hB X hC (U := U) r (n - r)).range
  let K (r : ℕ) := ((dG) (n - r) r).ker
  let I (r : ℕ) : Submodule ℂ (K r) := (Bdry r).comap (K r).subtype
  let D (r : ℕ) := (K r) ⧸ (I r)
  letI : ∀ r, AddCommGroup (D r) := fun r ↦ Submodule.Quotient.addCommGroup (p := I r)
  letI : ∀ r, Module ℂ (D r) := fun r ↦ Submodule.Quotient.module (I r)
  let toGradedKernel (r : ℕ) (hr : r ≤ n) : GC n r →ₗ[ℂ] K r :=
    R₀ (n - r) r n (Nat.sub_add_cancel hr)
  let q₀ (r : ℕ) (hr : r ≤ n) : GC n r →ₗ[ℂ] D r := (I r).mkQ.comp (toGradedKernel r hr)
  let q (r : ℕ) : GC n r →ₗ[ℂ] D r := if hr : r ≤ n then q₀ r hr else 0
  have hq (r : ℕ) (hr : r ≤ n) : q r = q₀ r hr := dif_pos hr
  letI : Module.Finite ℂ (linearCohomology (bM n) (δ n)) := by
    refine finite_linearCohomology_of_gradedComparisons («T» := D) (bM n) (δ n) (FM n) (FM (n + 1))
      hzero (n + 1) ht hb q ?_ ?_
    · intro r hr
      letI : Module.Finite ℂ (D r) := hfinite (n - r) r (Nat.sub_add_cancel (by omega))
      exact Module.Finite.of_injective (q r).range.subtype Subtype.val_injective
    · intro r hr z hz
      have hle : r ≤ n := by omega
      have he : q r z = (I r).mkQ (toGradedKernel r hle z) := LinearMap.congr_fun (hq r hle) z
      have hw : (I r).mkQ (toGradedKernel r hle z) = 0 := he.symm.trans hz
      have hmem : (toGradedKernel r hle z).val ∈ Bdry r := (Submodule.Quotient.mk_eq_zero (p := I r)).mp hw
      exact Q.matchedGradedCycle_boundary_correction hB X hC hred (n - r) r n
        (Nat.sub_add_cancel hle) z hmem
  obtain ⟨e⟩ := (J).nonempty_multiplicityCohomologyEquiv (U := U) hred n
  let e₀ : linearCohomology (bM n) (δ n) ≃ₗ[ℂ] Hom ℂ B U ((J).cohomology n).V := e
  exact Module.Finite.equiv e₀


/-- Exactness in the compact cochain directions above the transverse
degree makes each rational cocycle in that total degree a coboundary. -/
theorem nilradicalMultiplicityCycle_mem_range_above_transverse_of_exact
    [FiniteDimensional ℂ U] (hred : IsLinearlyReductive.{u} B) (n : ℕ)
    (hn : Q.noncompactRadicalDegree < n + 1)
    (hex : ∀ a r, a + r = n + 1 → r ≤ Q.noncompactRadicalDegree →
      Q.GradedNilradicalMultiplicityExact hB X hC U a r)
    (f : M (n + 1)) (hf : δ (n + 1) f = 0) :
    f ∈ LinearMap.range (δ n) := by
  let R := Q.noncompactRadicalDegree
  have hstep (r : ℕ) (hr : r < R + 1) (v : M (n + 1))
      (hv : v ∈ FM (n + 1) r) (hd : δ (n + 1) v ∈ FM (n + 2) (r + 1)) :
      ∃ w, v - δ n w ∈ FM (n + 1) (r + 1) := by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + r := ⟨n - r, by omega⟩
    exact Q.positive_filtration_step hB X hC hred a r
      (hex (a + 1) r (by omega) (Nat.le_of_lt_succ hr)) v hv hd
  obtain ⟨g, hg, _, he⟩ :=
    Q.exists_nilradicalMultiplicityRepresentative_in_filtration hB X n (R + 1)
      hstep f (hf.symm ▸ (FM (n + 2) (R + 1)).zero_mem)
  have hg₀ : g = 0 := by
    letI := ((J).term (n + 1)).coaction
    apply Hom.ext
    intro u
    exact (Submodule.mem_bot ℂ).mp
      (Q.nilradicalCochainFiltration_eq_bot_above hB X (n + 1) (R + 1)
        (Nat.lt_succ_self _) ▸ hg u)
  simpa only [hg₀, sub_zero] using he

end ClassicalFPP.ProperThetaStableParabolic
