import ClassicalFPP.SectionEightPlaneColumnIdentities
import ClassicalFPP.SectionEightIntertwiningProduct
import ClassicalFPP.ShiftedAlternantTransitions

/-! Reflection identities on the exterior multiplicity for covariants
preserved by maps of Harish-Chandra modules. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical
namespace ClassicalFPP.SectionEight
open Signed PlaneOperators SectionNine ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {τ : Representation ℂ K W}
  {n : ℕ} {c : ℝ}
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n
variable (M : (Fin (n+1) → ℝ) → HC.{u} P)
  (s : ∀ x, (M x).obj.V)
  (T : ∀ x, (Fin (n+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap (M x).obj.compactAction)
  (b : ∀ x, (M x).obj.V →ₗ[ℂ] ℂ) (e : Fin (n+1) → W)
  (hb : ∀ x y i, b x (T x y (e i)) = y i)
  (X : W → g)
  (ha : ∀ x v, (M x).obj.lieAction (X v) (s x) =
    areaMap (planeMaps (T x)) (planeCoefficients c x) v)
  (hs : ∀ (x : Fin (n+1) → ℝ) (i : Fin n), x i.succ < x i.castSucc →
    fixedOnAreas M s (fun t ↦ planeMaps (T t)) x (x ∘ adjacent i)
      (fun f ↦ f i.castSucc = f i.succ))
  (he : ∀ (x : Fin (n+1) → ℝ), 0 < x (Fin.last n) →
    fixedOnAreas M s (fun t ↦ planeMaps (T t)) x (lastChange x)
      (fun f ↦ f (Fin.last n) = 0))

include hb ha hs he in
theorem column_transitions (hc : 0 ≤ c)
    {κ : Type} (F : (I → ℝ) → Matrix I κ ℂ)
    (hf : ∀ (x y : I → ℝ) (p : M x ⟶ M y), GK.linear p.hom (s x) = s y →
      ∀ j v, GK.linear p.hom (T x (fun i ↦ F x i j) v) = T y (fun i ↦ F y i j) v) :
    Transitions true 2 c F := by
  constructor
  · intro x i hi d u k j
    let y := x ∘ adjacent i
    obtain ⟨p,hp,hfix⟩ := hs x i hi
    let f := columnEntry (T x) (b y) e p k
    have hz (z : I → ℝ) (h : z i.castSucc = z i.succ) :
        f (fun t ↦ (z t : ℂ)) = (z k : ℂ) :=
      columnEntry_fixed (T x) (T y) (b y) e (hb y) p z (hfix z h) k
    have ht := columnEntry_character (T x) (T y) (b y) e (hb y) p hp X (ha x) (ha y) k
    have hw := exchange_column f k x i hz ht (fun t ↦ F x t j)
    have hn : f (fun t ↦ F x t j) = F y k j :=
      columnEntry_natural (T x) (T y) (b y) e (hb y) p (hf x y p hp j) k
    rw [hn] at hw
    rw [show ((2:ℝ):ℂ) = 2 by norm_num]
    exact hw
  intro _ x hx
  let y := lastChange x
  obtain ⟨p,hp,hfix⟩ := he x hx
  have ht (k : I) (j : κ) :
      ((c:ℂ)+x l) * F y k j = (if k = l then (c:ℂ)-x l else (c:ℂ)+x l) * F x k j := by
    let f := columnEntry (T x) (b y) e p k
    have hz (z : I → ℝ) (h : z l = 0) : f (fun t ↦ (z t : ℂ)) = (z k : ℂ) :=
      columnEntry_fixed (T x) (T y) (b y) e (hb y) p z (hfix z h) k
    have ha' := columnEntry_character (T x) (T y) (b y) e (hb y) p hp X (ha x) (ha y) k
    have hw := end_column f k x hz ha' (fun t ↦ F x t j)
    have hn : f (fun t ↦ F x t j) = F y k j :=
      columnEntry_natural (T x) (T y) (b y) e (hb y) p (hf x y p hp j) k
    rwa [hn] at hw
  constructor
  · intro k hk
    funext j
    have hn : (c:ℂ)+x l ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos hc hx).ne'
    have ht₀ := ht k j
    rw [if_neg hk] at ht₀
    exact mul_left_cancel₀ hn ht₀
  intro j
  have hz := ht l j
  rw [if_pos rfl] at hz
  exact hz

end ClassicalFPP.SectionEight
