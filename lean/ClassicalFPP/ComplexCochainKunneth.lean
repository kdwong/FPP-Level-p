import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.NatAntidiagonal

/-! The tensor product of cochain complexes over the complex field. -/

noncomputable section

open CategoryTheory Category Limits HomologicalComplex
open scoped MonoidalCategory

namespace ClassicalFPP

universe u

local notation "Vec" => ModuleCat.{u} ℂ
local notation "Ch" => CochainComplex Vec ℕ
local notation "shape" => ComplexShape.up ℕ
local notation "F" => MonoidalCategory.tensoringLeft Vec

instance cochainNatTensorSigns : (ComplexShape.up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : ℕ) ↦ (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by dsimp; omega
  add_rel p q r (hpq : p + 1 = q) := by dsimp; omega
  ε'_succ := by
    rintro p _ rfl
    dsimp
    rw [pow_add, pow_one, mul_neg, mul_one]

local notation "Total" => fun K L : Ch ↦ mapBifunctor K L (F) (shape)

private def cochainTensorDegreeIndex (n : ℕ) :
    {p : ℕ × ℕ // p.1 + p.2 = n} ≃ {p // p ∈ Finset.Nat.antidiagonal n} where
  toFun p := ⟨p.val, Finset.Nat.mem_antidiagonal.mpr p.property⟩
  invFun p := ⟨p.val, Finset.Nat.mem_antidiagonal.mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev cochainTensorSummand (K L : Ch) (p : ℕ × ℕ) : Vec :=
  (F.obj (K.X p.1)).obj (L.X p.2)

/-- A total degree of a tensor complex is the finite product of the tensor
terms in complementary degrees. -/
def complexCochainTensorDegreeIso (K L : Ch) (n : ℕ) :
    (Total K L).X n ≅ ModuleCat.of ℂ
      (∀ p : {p // p ∈ Finset.Nat.antidiagonal n}, cochainTensorSummand K L p.val) := by
  let I := {p : ℕ × ℕ // p.1 + p.2 = n}
  let E := cochainTensorDegreeIndex n
  let V := fun p : I ↦ cochainTensorSummand K L p.val
  letI : Fintype I := Fintype.ofEquiv _ E.symm
  change (∐ V) ≅ _
  exact ModuleCat.coprodIsoDirectSum V ≪≫
    ((DirectSum.linearEquivFunOnFintype ℂ I (fun p ↦ V p)).trans
      (LinearEquiv.piCongrLeft' ℂ (fun p ↦ V p) E)).toModuleIso

@[reassoc]
theorem ι_complexCochainTensorDegreeIso_hom (K L : Ch) (a b n : ℕ) (h : a + b = n) :
    ιMapBifunctor K L (F) (shape) a b n h ≫ (complexCochainTensorDegreeIso K L n).hom =
      ModuleCat.ofHom (LinearMap.single ℂ (fun p : {p // p ∈ Finset.Nat.antidiagonal n} ↦
        (cochainTensorSummand K L p.val : Type u)) ⟨(a,b), Finset.Nat.mem_antidiagonal.mpr h⟩) := by
  let I := {p : ℕ × ℕ // p.1 + p.2 = n}
  let E := cochainTensorDegreeIndex n
  let V := fun p : I ↦ cochainTensorSummand K L p.val
  letI : Fintype I := Fintype.ofEquiv _ E.symm
  let q : I := ⟨(a,b), h⟩
  change Sigma.ι V q ≫ (ModuleCat.coprodIsoDirectSum V).hom ≫
    ((DirectSum.linearEquivFunOnFintype ℂ I (fun p ↦ V p)).trans
      (LinearEquiv.piCongrLeft' ℂ (fun p ↦ V p) E)).toModuleIso.hom = _
  rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change LinearEquiv.piCongrLeft' ℂ (fun p ↦ V p) E
      (DirectSum.linearEquivFunOnFintype ℂ I (fun p ↦ V p) (DirectSum.lof ℂ I (fun p ↦ V p) q x)) =
    Pi.single (E q) x
  rw [DirectSum.linearEquivFunOnFintype_lof]
  funext p
  change Pi.single q x (E.symm p) = Pi.single (E q) x p
  by_cases hp : p = E q
  · subst p
    simp only [E.symm_apply_apply, Pi.single_eq_same]
  · have hn : E.symm p ≠ q := fun he ↦ hp (by rw [← he, E.apply_symm_apply])
    rw [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hp]

private theorem vectorSpace_injective (V : Vec) : Injective V := by
  constructor
  intro A B g f hf
  obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
  refine ⟨ModuleCat.ofHom (g.hom.comp r), ?_⟩
  ext x
  change g.hom (r (f.hom x)) = _
  rw [show r (f.hom x) = x from LinearMap.congr_fun hr x]
  rfl

/-- The cohomology groups of a complex, with zero differential. -/
def homologyAsCochainComplex (K : Ch) : Ch where
  X := K.homology
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

private theorem exists_homologyπ_section (K : Ch) (n : ℕ) :
    ∃ s : K.homology n ⟶ K.cycles n, s ≫ K.homologyπ n = 𝟙 _ := by
  obtain ⟨s, hs⟩ := (K.homologyπ n).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance))
  refine ⟨ModuleCat.ofHom s, ?_⟩
  ext x
  exact LinearMap.congr_fun hs x

private def homologyπSection (K : Ch) (n : ℕ) : K.homology n ⟶ K.cycles n :=
  (exists_homologyπ_section K n).choose

@[reassoc]
private theorem homologyπSection_comp (K : Ch) (n : ℕ) :
    homologyπSection K n ≫ K.homologyπ n = 𝟙 _ :=
  (exists_homologyπ_section K n).choose_spec

private def homologyRepresentatives (K : Ch) : homologyAsCochainComplex K ⟶ K where
  f n := homologyπSection K n ≫ K.iCycles n
  comm' i j _ := by
    change (homologyπSection K i ≫ K.iCycles i) ≫ K.d i j = 0 ≫ _
    rw [Category.assoc, K.iCycles_d, comp_zero, zero_comp]

private def zeroDifferentialHomologyData (K : Ch) (hd : ∀ i j, K.d i j = 0) (n : ℕ) :
    (K.sc n).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros _ (hd _ _) (hd _ _)

private def zeroDifferentialHomologyIso (K : Ch) (hd : ∀ i j, K.d i j = 0) (n : ℕ) :
    K.homology n ≅ K.X n := (zeroDifferentialHomologyData K hd n).homologyIso

@[reassoc]
private theorem zeroDifferentialHomologyIso_comp (K : Ch)
    (hd : ∀ i j, K.d i j = 0) (n : ℕ) :
    K.homologyπ n ≫ (zeroDifferentialHomologyIso K hd n).hom = K.iCycles n := by
  let h := zeroDifferentialHomologyData K hd n
  change (K.sc n).homologyπ ≫ h.homologyIso.hom = (K.sc n).iCycles
  have hi := h.cyclesIso_hom_comp_i
  change h.cyclesIso.hom ≫ 𝟙 _ = (K.sc n).iCycles at hi
  exact (h.homologyπ_comp_homologyIso_hom).trans hi

private theorem homologyRepresentatives_quasiIso (K : Ch) :
    QuasiIso (homologyRepresentatives K) := by
  rw [quasiIso_iff]
  intro i
  let L := homologyAsCochainComplex K
  let f := homologyRepresentatives K
  let e := zeroDifferentialHomologyIso L (by intro _ _; rfl) i
  have hmap : cyclesMap f i = L.iCycles i ≫ homologyπSection K i := by
    apply (cancel_mono (K.iCycles i)).mp
    rw [cyclesMap_i, Category.assoc]
    rfl
  have h : homologyMap f i = e.hom := by
    apply (cancel_epi (L.homologyπ i)).mp
    rw [homologyπ_naturality, hmap, Category.assoc, homologyπSection_comp, comp_id]
    exact (zeroDifferentialHomologyIso_comp L (by intro _ _; rfl) i).symm
  rw [h]
  infer_instance

/-- A complex of vector spaces is homotopy equivalent to the complex
of its cohomology groups with zero differential. The forward map sends
each cohomology class to a chosen representative cycle. -/
def cochainHomologyHomotopyEquiv (K : Ch) : HomotopyEquiv (homologyAsCochainComplex K) K := by
  letI (i : ℕ) : Injective (K.X i) := vectorSpace_injective _
  letI (i : ℕ) : Injective ((homologyAsCochainComplex K).X i) := vectorSpace_injective _
  exact ((CochainComplex.quasiIso_iff_of_injective (homologyRepresentatives K)).mp
    (homologyRepresentatives_quasiIso K)).choose

private theorem totalBifunctorMap_id (K L : Ch) :
    mapBifunctorMap (𝟙 K) (𝟙 L) (F) (shape) = 𝟙 (Total K L) := by
  simp [mapBifunctorMap]

private theorem totalBifunctorMap_comp {K K' K'' L L' L'' : Ch}
    (f : K ⟶ K') (g : K' ⟶ K'') (a : L ⟶ L') (b : L' ⟶ L'') :
    mapBifunctorMap (f ≫ g) (a ≫ b) (F) (shape) =
      mapBifunctorMap f a (F) (shape) ≫ mapBifunctorMap g b (F) (shape) := by
  let G := (F).mapBifunctorHomologicalComplex (shape) (shape)
  rw [mapBifunctorMap, mapBifunctorMap, mapBifunctorMap, ← Functor.map_comp]
  change HomologicalComplex₂.total.map ((G.map (f ≫ g)).app L ≫ (G.obj K'').map (a ≫ b)) _ =
    HomologicalComplex₂.total.map
      (((G.map f).app L ≫ (G.obj K').map a) ≫ ((G.map g).app L' ≫ (G.obj K'').map b)) _
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

private def tensorCochainHomotopyEquiv {K K' L L' : Ch}
    (e : HomotopyEquiv K K') (f : HomotopyEquiv L L') :
    HomotopyEquiv (Total K L) (Total K' L') where
  hom := mapBifunctorMap e.hom f.hom (F) (shape)
  inv := mapBifunctorMap e.inv f.inv (F) (shape)
  homotopyHomInvId := by
    rw [← totalBifunctorMap_comp, ← totalBifunctorMap_id]
    exact (mapBifunctorMapHomotopy₁ e.homotopyHomInvId (f.hom ≫ f.inv) (F) (shape)).trans
      (mapBifunctorMapHomotopy₂ (𝟙 K) f.homotopyHomInvId (F) (shape))
  homotopyInvHomId := by
    rw [← totalBifunctorMap_comp, ← totalBifunctorMap_id]
    exact (mapBifunctorMapHomotopy₁ e.homotopyInvHomId (f.inv ≫ f.hom) (F) (shape)).trans
      (mapBifunctorMapHomotopy₂ (𝟙 K') f.homotopyInvHomId (F) (shape))

/-- The total complex of the tensors of the cohomology groups is
homotopy equivalent to the total tensor complex of the original
complexes. The maps from both cohomology complexes are chosen cycle
representatives. -/
def cochainTensorHomologyHomotopyEquiv (K L : Ch) :
    HomotopyEquiv (Total (homologyAsCochainComplex K) (homologyAsCochainComplex L)) (Total K L) :=
  tensorCochainHomotopyEquiv (cochainHomologyHomotopyEquiv K) (cochainHomologyHomotopyEquiv L)

private theorem tensor_d_eq_zero (K L : Ch) (hK : ∀ i j, K.d i j = 0)
    (hL : ∀ i j, L.d i j = 0) (i j : ℕ) :
    (Total K L).d i j = 0 := by
  apply mapBifunctor.hom_ext
  intro a b h
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  have ha : (shape).Rel a (a + 1) := rfl
  have hb : (shape).Rel b (b + 1) := rfl
  rw [mapBifunctor.d₁_eq' K L (F) (shape) ha b j,
    mapBifunctor.d₂_eq' K L (F) (shape) a hb j]
  simp only [hK, hL, Functor.map_zero, NatTrans.zero_app, zero_comp, smul_zero, add_zero, comp_zero]

/-- The cohomology of the total tensor complex is the coproduct of
`H^a(K) ⊗ H^b(L)` over `a+b=n`. The target is the degree-`n`
object of the total tensor complex on the two graded cohomologies. -/
def complexCochainKunnethIso (K L : Ch) (n : ℕ) :
    (Total K L).homology n ≅ (Total (homologyAsCochainComplex K) (homologyAsCochainComplex L)).X n :=
  ((cochainTensorHomologyHomotopyEquiv K L).toHomologyIso n).symm ≪≫
    zeroDifferentialHomologyIso _ (tensor_d_eq_zero _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) n

end ClassicalFPP
