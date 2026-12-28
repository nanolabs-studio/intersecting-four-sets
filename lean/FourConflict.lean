module

public import FourTraces
import all FourTraces
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
Logical interface for the short test at 43. The proof checks the branching and
discard rules and the completeness of the abstract construction of a minimal
family. It does not evaluate the 6,782 terminal instances or their encodings.
-/
namespace Nano.Four

variable {α : Type} [DecidableEq α] {F K U A G : Finset (Finset α)}
    {W E T : Finset α} {x : α} {g : ℕ}

public noncomputable def candidates (K : Finset (Finset α)) (k : ℕ) :=
  by
    classical
    exact ((points K).powersetCard k).filter (hits K)

public theorem initial_lists (h : Problem F) (hk : K ⊆ F) (hp : noPair K) :
    traces F (points K) ⊆ candidates K 3 ∧ inside F (points K) ⊆ candidates K 4 := by
  classical
  constructor
  · intro T ht
    obtain ⟨hw,hs,hh,_⟩ := partners h hk hp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hw,hs⟩,hh⟩
  · intro E he
    obtain ⟨hw,hs,hh,_⟩ := inside_hits h hk he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hw,hs⟩,hh⟩

#print axioms initial_lists

/-- A proof tree. There is deliberately no constructor for a surviving leaf. -/
public inductive ClosedAt (W : Finset α) (g : ℕ) :
    Finset (Finset α) → Finset (Finset α) → Prop
  | short {U A : Finset (Finset α)} (small : U.card + A.card < g) : ClosedAt W g U A
  | average {U A : Finset (Finset α)} (small : (W.card + 1) * U.card < 4 * g) : ClosedAt W g U A
  | point {U A : Finset (Finset α)} (v : α)
      (small : U.card + (without U v).card + (without A v).card < g) : ClosedAt W g U A
  | single {U A : Finset (Finset α)} (t : Finset α) (alone : ∀ s ∈ U, ¬ Disjoint s t)
      (child : ClosedAt W g (U.erase t) A) : ClosedAt W g U A
  | fork {U A : Finset (Finset α)} (t : Finset α) (left : ClosedAt W g (U.erase t) A)
      (right : ClosedAt W g U (A.filter (fun a => ¬ Disjoint t a))) : ClosedAt W g U A

public theorem closed_sound (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (hx : x ∉ points K) (hm : ∀ y, deg F y ≤ deg F x)
    (tree : ClosedAt (points K) g U A)
    (hu : traces F (points K) ⊆ U) (ha : inside F (points K) ⊆ A) :
    F.card < g := by
  induction tree with
  | short small =>
    rw [← count_split h hk hp]
    exact lt_of_le_of_lt (Nat.add_le_add (Finset.card_le_card hu) (Finset.card_le_card ha)) small
  | average small =>
    have h₁ := (average_bound h hk hp hx hm).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hu))
    omega
  | @point U A v small =>
    have h₁ := point_bound h hk hp hx hm ha v
    have h₂ := Finset.card_le_card hu
    have h₃ := Finset.card_le_card (show without (traces F (points K)) v ⊆ without U v from
      fun _ he => Finset.mem_filter.mpr ⟨hu (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩)
    omega
  | single t alone _ ih =>
    apply ih _ ha
    intro s hs
    refine Finset.mem_erase.mpr ⟨?_,hu hs⟩
    rintro rfl
    obtain ⟨u,h₂,h₃⟩ := (partners h hk hp hs).2.2.2
    exact alone u (hu h₂) h₃
  | fork t _ _ ihL ihR =>
    by_cases ht : t ∈ traces F (points K)
    · apply ihR hu
      intro a he
      exact Finset.mem_filter.mpr ⟨ha he,(inside_hits h hk he).2.2.2 t ht⟩
    · apply ihL _ ha
      intro s hs
      exact Finset.mem_erase.mpr ⟨fun eq => ht (eq ▸ hs),hu hs⟩

#print axioms closed_sound

/-- The deletion witnesses used in the generator are confined to the current
support. A singleton has an empty witness. -/
public def Thin (G : Finset (Finset α)) : Prop :=
  ∀ E ∈ G, ∃ P ⊆ points G, P.card ≤ 2 ∧ Disjoint E P ∧ hits (G.erase E) P

public theorem thin_hereditary (hc : critical K) (sub : G ⊆ K) : Thin G := by
  intro E he
  obtain ⟨P,hp,hd,hh⟩ := hc.2 E (sub he)
  refine ⟨P ∩ points G,Finset.inter_subset_right,
    (Finset.card_le_card Finset.inter_subset_left).trans hp,
    Disjoint.mono_right Finset.inter_subset_left hd,?_⟩
  intro A ha
  obtain ⟨hne,hg⟩ := Finset.mem_erase.mp ha
  obtain ⟨z,hz,hp'⟩ := Finset.not_disjoint_iff.mp
    (hh A (Finset.mem_erase.mpr ⟨hne,sub hg⟩))
  exact Finset.not_disjoint_iff.mpr ⟨z,hz,Finset.mem_inter.mpr ⟨hp',subset_points hg hz⟩⟩

#print axioms thin_hereditary

public def Rule (pick : Finset (Finset α) → Finset α) : Prop :=
  ∀ G, ¬ noPair G → pick G ⊆ points G ∧ (pick G).card ≤ 2 ∧ hits G (pick G)

public theorem rule_exists (α : Type) [DecidableEq α] :
    ∃ pick : Finset (Finset α) → Finset α, Rule pick := by
  classical
  have lemma₁ : ∀ G : Finset (Finset α), ∃ P : Finset α,
      ¬noPair G → P ⊆ points G ∧ P.card ≤ 2 ∧ hits G P := by
    intro G
    by_cases h : noPair G
    · exact ⟨∅,fun no => (no h).elim⟩
    have have_pair : ∃ U : Finset α, U.card ≤ 2 ∧ hits G U := by
      by_contra none
      apply h
      intro U hu
      by_contra miss
      exact none ⟨U,hu,fun E he hd => miss ⟨E,he,hd⟩⟩
    obtain ⟨U,hu,hh⟩ := have_pair
    refine ⟨U ∩ points G,fun _ => ⟨Finset.inter_subset_right,
      (Finset.card_le_card Finset.inter_subset_left).trans hu,?_⟩⟩
    intro E he
    obtain ⟨z,hz,hzu⟩ := Finset.not_disjoint_iff.mp (hh E he)
    exact Finset.not_disjoint_iff.mpr ⟨z,hz,Finset.mem_inter.mpr ⟨hzu,subset_points he hz⟩⟩
  exact ⟨fun G => Classical.choose (lemma₁ G),fun G => Classical.choose_spec (lemma₁ G)⟩

#print axioms rule_exists

/-- Let the choice of a covering pair depend on the current rows. -/
public inductive Reached (pick : Finset (Finset α) → Finset α) :
    Finset (Finset α) → Prop
  | start {E : Finset α} (size : E.card = 4) : Reached pick {E}
  | grow {G : Finset (Finset α)} {E : Finset α} (earlier : Reached pick G)
      (step : ¬noPair G) (size : E.card = 4) (avoids : Disjoint E (pick G))
      (meets : hits G E) (thin : Thin (insert E G)) : Reached pick (insert E G)

public theorem proper_pair (hc : critical K) (sub : G ⊆ K) (ne : G ≠ K) :
    ¬noPair G := by
  obtain ⟨E,hk,hm⟩ := Finset.exists_of_ssubset (show G ⊂ K from
    ⟨sub,fun h => ne (Finset.Subset.antisymm sub h)⟩)
  obtain ⟨P,hp,_,hh⟩ := hc.2 E hk
  intro no
  obtain ⟨B,hb,hb'⟩ := no P hp
  exact hh B (Finset.mem_erase.mpr ⟨fun eq => hm (eq ▸ hb),sub hb⟩) hb'

#print axioms proper_pair

public theorem all_reached (pick : Finset (Finset α) → Finset α) (rule : Rule pick)
    (hc : critical K) (h4 : ∀ E ∈ K, E.card = 4)
    (hi : ∀ E ∈ K, ∀ A ∈ K, ¬Disjoint E A) : Reached pick K := by
  classical
  let L := K.powerset.filter (Reached pick)
  obtain ⟨E,he,_⟩ := hc.1 ∅ (by simp)
  have nonempty : L.Nonempty := by
    refine ⟨{E}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,.start (h4 E he)⟩⟩
    exact Finset.singleton_subset_iff.mpr he
  obtain ⟨G,hg,hbig⟩ := Finset.exists_max_image L Finset.card nonempty
  obtain ⟨sub,prev⟩ := Finset.mem_filter.mp hg
  have gk := Finset.mem_powerset.mp sub
  by_cases eq : G=K
  · exact eq ▸ prev
  have proper := proper_pair hc gk eq
  obtain ⟨_,two,block⟩ := rule G proper
  obtain ⟨A,ha,miss⟩ := hc.1 _ two
  have fresh : A ∉ G := fun h => block A h miss
  have bigger : insert A G ⊆ K := Finset.insert_subset_iff.mpr ⟨ha,gk⟩
  have next : insert A G ∈ L := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr bigger,
      .grow prev proper (h4 A ha) miss (fun B hb => hi B (gk hb) A ha)
        (thin_hereditary hc bigger)⟩
  have h := hbig _ next
  rw [Finset.card_insert_of_notMem fresh] at h
  omega

#print axioms all_reached

/-- The outstanding hypothesis asks for a closed tree only for terminal outputs
of the construction. Enumerating them and instantiating the trees are external. -/
public theorem upper_of_closed_outputs
    (pick : Finset (Finset α) → Finset α) (rule : Rule pick)
    (test : ∀ K, Reached pick K → noPair K →
      ClosedAt (points K) 43 (candidates K 3) (candidates K 4))
    (h : Problem F) : F.card ≤ 42 := by
  obtain ⟨x,_,hm⟩ := maximum_point h
  obtain ⟨K,hk,hx,hc⟩ := kernel h x
  have reached := all_reached pick rule hc (fun E he => h.uniform E (hk he))
    (fun E he A ha => h.intersects E (hk he) A (hk ha))
  obtain ⟨hu,ha⟩ := initial_lists h hk hc.1
  have hlt := closed_sound h hk hc.1 hx hm (test K reached hc.1) hu ha
  omega

#print axioms upper_of_closed_outputs

end Nano.Four
