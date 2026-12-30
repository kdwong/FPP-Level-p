import AlgebraicFPP.CharacterCoefficient
import AlgebraicFPP.CharacterSubmodule

/-! The cyclic Harish-Chandra submodule associated with a normalized character coefficient. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {M : HC.{0} R.pair}
namespace CharacterCoefficient
variable (F : CharacterCoefficient R M)

theorem vector_ne_zero : F.vector ≠ 0 := by
  intro h
  have h₁ := F.normalized
  rw [h,map_zero] at h₁
  exact zero_ne_one h₁

theorem eigenline
    (hs : ∀ v w, (∀ k, F.value (M.obj.compactAction k v) =
      F.value (M.obj.compactAction k w)) → v = w)
    (v : M.obj.V) (hv : ∀ k, M.obj.compactAction k v = F.character k • v) :
    v = F.value v • F.vector := by
  apply hs
  intro k
  rw [hv,map_smul,map_smul,F.eigen,map_smul,map_smul,F.normalized]
  simp only [smul_eq_mul,one_mul,mul_comm]

def cyclicModule : HC.{0} R.pair :=
  cyclicHC M.obj F.character F.vector F.eigen ((GK.isHC_iff _).mp M.property).2.1

def cyclicInclusion : F.cyclicModule ⟶ M :=
  ObjectProperty.homMk (GK.inclusion (X := M.obj)
    (characterSpan M.obj F.character F.vector F.eigen))

def generator : F.cyclicModule.obj.V :=
  characterVector M.obj F.character F.vector F.eigen

local notation "Y" => F.cyclicModule
local notation "i₀" => GK.linear F.cyclicInclusion.hom
local notation "w" => F.generator

theorem inclusion_injective : Function.Injective (i₀) :=
  fun _ _ h ↦ Subtype.ext h

theorem inclusion_generator : (i₀) w = F.vector := rfl

theorem generator_cyclic : cyclicSpace (Y).obj.lieAction w = ⊤ :=
  characterSpan_cyclic M.obj F.character F.vector F.eigen

theorem generator_eigen (k : R.K) :
    (Y).obj.compactAction k w = F.character k • w := by
  apply F.inclusion_injective
  rw [GK.group,map_smul,F.inclusion_generator,F.eigen]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ R.K V}

/-- A compact map taking values in the cyclic span, regarded as a
map to the corresponding Harish-Chandra module. -/
def intoCyclic (T : τ.IntertwiningMap M.obj.compactAction)
    (h : ∀ v, T v ∈ cyclicSpace M.obj.lieAction F.vector) :
    τ.IntertwiningMap (Y).obj.compactAction :=
  ⟨T.toLinearMap.codRestrict (characterSpan M.obj F.character F.vector F.eigen).toSubmodule h,
    fun k ↦ LinearMap.ext fun v ↦ Subtype.ext (T.isIntertwining _ _ k v)⟩

theorem intoCyclic_apply (T : τ.IntertwiningMap M.obj.compactAction)
    (h : ∀ v, T v ∈ cyclicSpace M.obj.lieAction F.vector) (v : V) :
    (i₀) (F.intoCyclic T h v) = T v := rfl

end CharacterCoefficient

end ClassicalFPP.ABPTV
