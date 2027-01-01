-- SPDX-License-Identifier: 0BSD
import CancerLib.JointLabelParity

/-!
# Direct aggregate joint-label transport

Cross-parity transfers are filled first. Matching the remaining supplies and
demands within each parity permits simultaneous minimization of moved count
and bit edits. This is an aggregate integer-count construction, not an
individual record identification or an empirical claim.
-/

namespace CancerLib.JointLabelDirectTransport
open CancerLib.JointLabelLedger CancerLib.JointLabelParity

structure Pair where
  x : Int
  y : Int

def Pair.total (p : Pair) : Int := p.x + p.y
def Pair.nonneg (p : Pair) : Prop := 0 ≤ p.x ∧ 0 ≤ p.y
def Pair.le (p q : Pair) : Prop := p.x ≤ q.x ∧ p.y ≤ q.y
def Pair.add (p q : Pair) : Pair := ⟨p.x+q.x,p.y+q.y⟩
def Pair.sub (p q : Pair) : Pair := ⟨p.x-q.x,p.y-q.y⟩

private theorem pair_eq {p q : Pair} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q
  simp_all

theorem Pair.total_add (p q : Pair) : (p.add q).total = p.total + q.total := by
  simp only [Pair.add, Pair.total]
  omega

theorem Pair.total_sub (p q : Pair) : (p.sub q).total = p.total - q.total := by
  simp only [Pair.sub, Pair.total]
  omega

private theorem sub_nonneg {p q : Pair} (h : q.le p) : (p.sub q).nonneg := by
  simp only [Pair.le, Pair.sub, Pair.nonneg] at *
  omega

private theorem add_sub_cancel (p q : Pair) : q.add (p.sub q) = p := by
  apply pair_eq <;> simp only [Pair.add, Pair.sub] <;> omega

structure Block where
  aa : Int
  ab : Int
  ba : Int
  bb : Int

def Block.rows (b : Block) : Pair := ⟨b.aa+b.ab,b.ba+b.bb⟩
def Block.cols (b : Block) : Pair := ⟨b.aa+b.ba,b.ab+b.bb⟩
def Block.mass (b : Block) : Int := b.aa+b.ab+b.ba+b.bb
def Block.nonneg (b : Block) : Prop :=
  0 ≤ b.aa ∧ 0 ≤ b.ab ∧ 0 ≤ b.ba ∧ 0 ≤ b.bb

theorem Block.rows_total (b : Block) : b.rows.total = b.mass := by
  simp only [Block.rows, Pair.total, Block.mass]
  omega

theorem Block.cols_total (b : Block) : b.cols.total = b.mass := by
  simp only [Block.cols, Pair.total, Block.mass]
  omega

def lower (a b : Int) : Int := if a ≤ b then a else b

private theorem lower_spec (a b : Int) :
    lower a b ≤ a ∧ lower a b ≤ b ∧ (lower a b = a ∨ lower a b = b) := by
  unfold lower
  split <;> omega

/-- Fill a maximal rectangular two-by-two block without exceeding either
side's capacities. The row and column sums are chosen before the cells. -/
def fill (s d : Pair) : Block :=
  let t := lower s.total d.total
  let r := lower s.x t
  let c := lower d.x t
  let z := lower r c
  ⟨z,r-z,c-z,t-r-c+z⟩

theorem fill_mass (s d : Pair) : (fill s d).mass = lower s.total d.total := by
  simp only [fill, Block.mass]
  omega

theorem fill_fits (s d : Pair) (hs : s.nonneg) (hd : d.nonneg) :
    (fill s d).nonneg ∧ (fill s d).rows.le s ∧ (fill s d).cols.le d := by
  let t := lower s.total d.total
  let r := lower s.x t
  let c := lower d.x t
  let z := lower r c
  have ht := lower_spec s.total d.total
  have hr := lower_spec s.x t
  have hc := lower_spec d.x t
  have hz := lower_spec r c
  change t ≤ s.total ∧ t ≤ d.total ∧ (t = s.total ∨ t = d.total) at ht
  change r ≤ s.x ∧ r ≤ t ∧ (r = s.x ∨ r = t) at hr
  change c ≤ d.x ∧ c ≤ t ∧ (c = d.x ∨ c = t) at hc
  change z ≤ r ∧ z ≤ c ∧ (z = r ∨ z = c) at hz
  simp only [Pair.total] at ht
  simp only [Pair.nonneg] at hs hd
  change (0 ≤ z ∧ 0 ≤ r-z ∧ 0 ≤ c-z ∧ 0 ≤ t-r-c+z) ∧
    (z+(r-z) ≤ s.x ∧ (c-z)+(t-r-c+z) ≤ s.y) ∧
    (z+(c-z) ≤ d.x ∧ (r-z)+(t-r-c+z) ≤ d.y)
  omega

theorem fill_exhausts (s d : Pair) (hs : s.nonneg) (hd : d.nonneg)
    (ht : s.total = d.total) : (fill s d).rows = s ∧ (fill s d).cols = d := by
  have h := fill_fits s d hs hd
  have hm := fill_mass s d
  have hmin := lower_spec s.total d.total
  have hr := (fill s d).rows_total
  have hc := (fill s d).cols_total
  simp only [Pair.le] at h
  simp only [Pair.total] at *
  constructor
  · apply pair_eq <;> omega
  · apply pair_eq <;> omega

/-- Blocks are ordered by source parity and target parity. -/
structure Transport where
  eo : Block
  oe : Block
  ee : Block
  oo : Block

def Transport.ok (p : Transport) (se so de do_ : Pair) : Prop :=
  (p.eo.nonneg ∧ p.oe.nonneg ∧ p.ee.nonneg ∧ p.oo.nonneg) ∧
  p.eo.rows.add p.ee.rows = se ∧ p.oe.rows.add p.oo.rows = so ∧
  p.oe.cols.add p.ee.cols = de ∧ p.eo.cols.add p.oo.cols = do_

def Transport.total (p : Transport) : Int :=
  p.eo.mass+p.oe.mass+p.ee.mass+p.oo.mass

def Transport.diagonal (p : Transport) : Int :=
  p.ee.aa+p.ee.bb+p.oo.aa+p.oo.bb

def Transport.changed (p : Transport) : Int := p.total-p.diagonal

def Transport.bitCost (p : Transport) : Int :=
  p.eo.mass+p.oe.mass+2*(p.ee.ab+p.ee.ba+p.oo.ab+p.oo.ba)

/-- First match cross-parity supplies, then match the remaining same-parity
supplies. This never needs a transfer through a third cell. -/
def construct (se so de do_ : Pair) : Transport :=
  let eo := fill se do_
  let oe := fill so de
  ⟨eo,oe,fill (se.sub eo.rows) (de.sub oe.cols),
    fill (so.sub oe.rows) (do_.sub eo.cols)⟩

theorem remaining_balance (se so de do_ : Pair)
    (ht : se.total+so.total = de.total+do_.total) :
    (se.sub (fill se do_).rows).total = (de.sub (fill so de).cols).total ∧
    (so.sub (fill so de).rows).total = (do_.sub (fill se do_).cols).total := by
  simp only [Pair.total_sub, Block.rows_total, Block.cols_total, fill_mass]
  have h₁ := lower_spec se.total do_.total
  have h₂ := lower_spec so.total de.total
  omega

theorem construct_ok (se so de do_ : Pair) (hse : se.nonneg) (hso : so.nonneg)
    (hde : de.nonneg) (hdo : do_.nonneg)
    (ht : se.total+so.total = de.total+do_.total) :
    (construct se so de do_).ok se so de do_ := by
  let eo := fill se do_
  let oe := fill so de
  have he := fill_fits se do_ hse hdo
  have ho := fill_fits so de hso hde
  have hrem := remaining_balance se so de do_ ht
  have ree := fill_exhausts (se.sub eo.rows) (de.sub oe.cols)
    (sub_nonneg he.2.1) (sub_nonneg ho.2.2) hrem.1
  have roo := fill_exhausts (so.sub oe.rows) (do_.sub eo.cols)
    (sub_nonneg ho.2.1) (sub_nonneg he.2.2) hrem.2
  have nee := (fill_fits (se.sub eo.rows) (de.sub oe.cols)
    (sub_nonneg he.2.1) (sub_nonneg ho.2.2)).1
  have noo := (fill_fits (so.sub oe.rows) (do_.sub eo.cols)
    (sub_nonneg ho.2.1) (sub_nonneg he.2.2)).1
  change (eo.nonneg ∧ oe.nonneg ∧
      (fill (se.sub eo.rows) (de.sub oe.cols)).nonneg ∧
      (fill (so.sub oe.rows) (do_.sub eo.cols)).nonneg) ∧
    eo.rows.add (fill (se.sub eo.rows) (de.sub oe.cols)).rows = se ∧
    oe.rows.add (fill (so.sub oe.rows) (do_.sub eo.cols)).rows = so ∧
    oe.cols.add (fill (se.sub eo.rows) (de.sub oe.cols)).cols = de ∧
    eo.cols.add (fill (so.sub oe.rows) (do_.sub eo.cols)).cols = do_
  rw [ree.1,roo.1,ree.2,roo.2]
  exact ⟨⟨he.1,ho.1,nee,noo⟩,add_sub_cancel se eo.rows,
    add_sub_cancel so oe.rows,add_sub_cancel de oe.cols,add_sub_cancel do_ eo.cols⟩

theorem transport_total {p : Transport} {se so de do_ : Pair}
    (h : p.ok se so de do_) : p.total = se.total+so.total := by
  have he := congrArg Pair.total h.2.1
  have ho := congrArg Pair.total h.2.2.1
  simp only [Pair.total_add, Block.rows_total] at he ho
  unfold Transport.total
  omega

def pos (x : Int) : Int := if 0 ≤ x then x else 0

private theorem pos_parts (x : Int) :
    0 ≤ pos x ∧ 0 ≤ pos (-x) ∧ pos x-pos (-x)=x ∧
      pos x+pos (-x)=absZ x ∧ (pos x=0 ∨ pos (-x)=0) := by
  unfold pos absZ
  split <;> split <;> omega

def supplyEven (v : Quad) : Pair := ⟨pos v.a,pos v.c⟩
def supplyOdd (v : Quad) : Pair := ⟨pos v.b,pos v.d⟩
def demandEven (v : Quad) : Pair := ⟨pos (-v.a),pos (-v.c)⟩
def demandOdd (v : Quad) : Pair := ⟨pos (-v.b),pos (-v.d)⟩

def direct (old new : Counts) : Transport :=
  let v := delta old new
  construct (supplyEven v) (supplyOdd v) (demandEven v) (demandOdd v)

def fewestChanged (old new : Counts) : Int :=
  let v := delta old new
  (supplyEven v).total + (supplyOdd v).total

theorem direct_ok (old new : Counts) (ht : old.total = new.total) :
    let v := delta old new
    (direct old new).ok (supplyEven v) (supplyOdd v) (demandEven v) (demandOdd v) := by
  let v := delta old new
  have ha := pos_parts v.a
  have hb := pos_parts v.b
  have hc := pos_parts v.c
  have hd := pos_parts v.d
  have hz : v.a+v.b+v.c+v.d = 0 := by
    change (↑old.c00 : Int) - ↑new.c00 + (↑old.c01 - ↑new.c01) +
      (↑old.c11 - ↑new.c11) + (↑old.c10 - ↑new.c10) = 0
    unfold Counts.total at ht
    omega
  change (construct (supplyEven v) (supplyOdd v) (demandEven v) (demandOdd v)).ok
    (supplyEven v) (supplyOdd v) (demandEven v) (demandOdd v)
  apply construct_ok
  all_goals simp only [supplyEven,supplyOdd,demandEven,demandOdd,Pair.nonneg,Pair.total]
  all_goals omega

/-- A cell cannot simultaneously supply and demand a positive transfer;
therefore the same-parity blocks of the surplus plan have zero diagonal. -/
theorem direct_no_diagonal (old new : Counts) (ht : old.total = new.total) :
    let p := direct old new
    p.ee.aa=0 ∧ p.ee.bb=0 ∧ p.oo.aa=0 ∧ p.oo.bb=0 := by
  let p := direct old new
  let v := delta old new
  have h := direct_ok old new ht
  change p.ok (supplyEven v) (supplyOdd v) (demandEven v) (demandOdd v) at h
  have ha := pos_parts v.a
  have hb := pos_parts v.b
  have hc := pos_parts v.c
  have hd := pos_parts v.d
  rcases h with ⟨hn,hrE,hrO,hcE,hcO⟩
  have re1 := congrArg Pair.x hrE
  have re2 := congrArg Pair.y hrE
  have ro1 := congrArg Pair.x hrO
  have ro2 := congrArg Pair.y hrO
  have ce1 := congrArg Pair.x hcE
  have ce2 := congrArg Pair.y hcE
  have co1 := congrArg Pair.x hcO
  have co2 := congrArg Pair.y hcO
  simp only [Block.nonneg] at hn
  simp only [Pair.add,Block.rows,Block.cols,supplyEven,supplyOdd,demandEven,demandOdd]
    at re1 re2 ro1 ro2 ce1 ce2 co1 co2
  change p.ee.aa=0 ∧ p.ee.bb=0 ∧ p.oo.aa=0 ∧ p.oo.bb=0
  omega

/-- Direct aggregate transport changes exactly the sum of positive cell
discrepancies. The existing parity theorem determines its bit cost. -/
theorem direct_costs (old new : Counts) (ht : old.total = new.total) :
    (direct old new).changed = fewestChanged old new ∧
    (direct old new).bitCost = minimum old new := by
  let v := delta old new
  let p := direct old new
  have hp := direct_ok old new ht
  change p.ok (supplyEven v) (supplyOdd v) (demandEven v) (demandOdd v) at hp
  have hdiag := direct_no_diagonal old new ht
  change p.ee.aa=0 ∧ p.ee.bb=0 ∧ p.oo.aa=0 ∧ p.oo.bb=0 at hdiag
  have hm := transport_total hp
  have he : p.eo.mass = lower (supplyEven v).total (demandOdd v).total :=
    fill_mass _ _
  have ho : p.oe.mass = lower (supplyOdd v).total (demandEven v).total :=
    fill_mass _ _
  have hle := lower_spec (supplyEven v).total (demandOdd v).total
  have hlo := lower_spec (supplyOdd v).total (demandEven v).total
  have ha := pos_parts v.a
  have hb := pos_parts v.b
  have hc := pos_parts v.c
  have hd := pos_parts v.d
  have hz : v.a+v.b+v.c+v.d = 0 := by
    change (↑old.c00 : Int) - ↑new.c00 + (↑old.c01 - ↑new.c01) +
      (↑old.c11 - ↑new.c11) + (↑old.c10 - ↑new.c10) = 0
    unfold Counts.total at ht
    omega
  rw [minimum_eq_parity old new ht]
  change p.changed = (supplyEven v).total+(supplyOdd v).total ∧
    p.bitCost = (if absZ v.a + absZ v.c ≤ absZ v.b + absZ v.d
      then absZ v.b + absZ v.d else absZ v.a + absZ v.c)
  simp only [Transport.changed,Transport.diagonal,Transport.bitCost,
    Transport.total,Block.mass,Pair.total,supplyEven,supplyOdd,demandEven,demandOdd]
    at hm he ho hle hlo ⊢
  split <;> omega


def oldEven (x : Counts) : Pair := ⟨x.c00,x.c11⟩
def oldOdd (x : Counts) : Pair := ⟨x.c01,x.c10⟩

private theorem edge_bounds (v outgoing incoming : Int) (ho : 0 ≤ outgoing)
    (hi : 0 ≤ incoming) (he : v = outgoing-incoming) :
    pos v ≤ outgoing ∧ absZ v ≤ outgoing+incoming := by
  unfold pos absZ
  split <;> omega

/-- Arbitrary aggregate couplings, including those that unnecessarily
change balanced cells, cannot improve either cost. Diagonal mass is retained,
not counted as a changed record or bit edit. -/
theorem full_lower (old new : Counts) (ht : old.total = new.total)
    (p : Transport) (h : p.ok (oldEven old) (oldOdd old) (oldEven new) (oldOdd new)) :
    fewestChanged old new ≤ p.changed ∧ minimum old new ≤ p.bitCost := by
  let v := delta old new
  rcases h with ⟨hn,hrE,hrO,hcE,hcO⟩
  have re1 := congrArg Pair.x hrE
  have re2 := congrArg Pair.y hrE
  have ro1 := congrArg Pair.x hrO
  have ro2 := congrArg Pair.y hrO
  have ce1 := congrArg Pair.x hcE
  have ce2 := congrArg Pair.y hcE
  have co1 := congrArg Pair.x hcO
  have co2 := congrArg Pair.y hcO
  simp only [Block.nonneg] at hn
  simp only [Pair.add,Block.rows,Block.cols,oldEven,oldOdd]
    at re1 re2 ro1 ro2 ce1 ce2 co1 co2
  have ha : v.a = (p.eo.aa+p.eo.ab+p.ee.ab) -
      (p.oe.aa+p.oe.ba+p.ee.ba) := by
    change (↑old.c00 : Int) - ↑new.c00 = _
    omega
  have hc : v.c = (p.eo.ba+p.eo.bb+p.ee.ba) -
      (p.oe.ab+p.oe.bb+p.ee.ab) := by
    change (↑old.c11 : Int) - ↑new.c11 = _
    omega
  have hb : v.b = (p.oe.aa+p.oe.ab+p.oo.ab) -
      (p.eo.aa+p.eo.ba+p.oo.ba) := by
    change (↑old.c01 : Int) - ↑new.c01 = _
    omega
  have hd : v.d = (p.oe.ba+p.oe.bb+p.oo.ba) -
      (p.eo.ab+p.eo.bb+p.oo.ab) := by
    change (↑old.c10 : Int) - ↑new.c10 = _
    omega
  have ea := edge_bounds _ _ _ (by omega) (by omega) ha
  have eb := edge_bounds _ _ _ (by omega) (by omega) hb
  have ec := edge_bounds _ _ _ (by omega) (by omega) hc
  have ed := edge_bounds _ _ _ (by omega) (by omega) hd
  rw [minimum_eq_parity old new ht]
  change pos v.a+pos v.c+(pos v.b+pos v.d) ≤ p.changed ∧
    (if absZ v.a+absZ v.c ≤ absZ v.b+absZ v.d
      then absZ v.b+absZ v.d else absZ v.a+absZ v.c) ≤ p.bitCost
  simp only [Transport.changed,Transport.diagonal,Transport.total,
    Transport.bitCost,Block.mass]
  split <;> omega

/-- Put the retained counts on the diagonal of the surplus transport. -/
def fullDirect (old new : Counts) : Transport :=
  let v := delta old new
  let p := direct old new
  ⟨p.eo,p.oe,
    ⟨p.ee.aa+(old.c00 : Int)-pos v.a,p.ee.ab,p.ee.ba,
      p.ee.bb+(old.c11 : Int)-pos v.c⟩,
    ⟨p.oo.aa+(old.c01 : Int)-pos v.b,p.oo.ab,p.oo.ba,
      p.oo.bb+(old.c10 : Int)-pos v.d⟩⟩

private theorem retained_spec (o n : Nat) :
    0 ≤ (o : Int)-pos ((o : Int)-n) ∧
      (o : Int)-pos ((o : Int)-n)+pos (-((o : Int)-n)) = (n : Int) := by
  unfold pos
  split <;> split <;> omega

theorem fullDirect_ok (old new : Counts) (ht : old.total = new.total) :
    (fullDirect old new).ok (oldEven old) (oldOdd old) (oldEven new) (oldOdd new) := by
  let v := delta old new
  let p := direct old new
  have hp := direct_ok old new ht
  change p.ok (supplyEven v) (supplyOdd v) (demandEven v) (demandOdd v) at hp
  rcases hp with ⟨hn,hrE,hrO,hcE,hcO⟩
  have re1 := congrArg Pair.x hrE
  have re2 := congrArg Pair.y hrE
  have ro1 := congrArg Pair.x hrO
  have ro2 := congrArg Pair.y hrO
  have ce1 := congrArg Pair.x hcE
  have ce2 := congrArg Pair.y hcE
  have co1 := congrArg Pair.x hcO
  have co2 := congrArg Pair.y hcO
  simp only [Block.nonneg] at hn
  simp only [Pair.add,Block.rows,Block.cols,supplyEven,supplyOdd,demandEven,demandOdd]
    at re1 re2 ro1 ro2 ce1 ce2 co1 co2
  have ha := retained_spec old.c00 new.c00
  have hb := retained_spec old.c01 new.c01
  have hc := retained_spec old.c11 new.c11
  have hd := retained_spec old.c10 new.c10
  change 0 ≤ (old.c00 : Int)-pos v.a ∧
    (old.c00 : Int)-pos v.a+pos (-v.a) = (new.c00 : Int) at ha
  change 0 ≤ (old.c01 : Int)-pos v.b ∧
    (old.c01 : Int)-pos v.b+pos (-v.b) = (new.c01 : Int) at hb
  change 0 ≤ (old.c11 : Int)-pos v.c ∧
    (old.c11 : Int)-pos v.c+pos (-v.c) = (new.c11 : Int) at hc
  change 0 ≤ (old.c10 : Int)-pos v.d ∧
    (old.c10 : Int)-pos v.d+pos (-v.d) = (new.c10 : Int) at hd
  change (Transport.mk p.eo p.oe
    ⟨p.ee.aa+(old.c00 : Int)-pos v.a,p.ee.ab,p.ee.ba,
      p.ee.bb+(old.c11 : Int)-pos v.c⟩
    ⟨p.oo.aa+(old.c01 : Int)-pos v.b,p.oo.ab,p.oo.ba,
      p.oo.bb+(old.c10 : Int)-pos v.d⟩).ok
    (oldEven old) (oldOdd old) (oldEven new) (oldOdd new)
  refine ⟨⟨hn.1,hn.2.1,?_,?_⟩,?_,?_,?_,?_⟩
  · simp only [Block.nonneg]
    omega
  · simp only [Block.nonneg]
    omega
  · apply pair_eq <;> simp only [Pair.add,Block.rows,oldEven] <;> omega
  · apply pair_eq <;> simp only [Pair.add,Block.rows,oldOdd] <;> omega
  · apply pair_eq <;> simp only [Pair.add,Block.cols,oldEven] <;> omega
  · apply pair_eq <;> simp only [Pair.add,Block.cols,oldOdd] <;> omega

theorem fullDirect_costs (old new : Counts) (ht : old.total = new.total) :
    (fullDirect old new).changed = fewestChanged old new ∧
    (fullDirect old new).bitCost = minimum old new := by
  have h := direct_costs old new ht
  simp only [fullDirect,Transport.changed,Transport.diagonal,Transport.total,
    Transport.bitCost,Block.mass] at h ⊢
  omega

/-- Existence of a coupling attaining both independent lower bounds. -/
theorem simultaneous_minimum (old new : Counts) (ht : old.total = new.total) :
    ∃ p : Transport, p.ok (oldEven old) (oldOdd old) (oldEven new) (oldOdd new) ∧
      p.changed = fewestChanged old new ∧ p.bitCost = minimum old new :=
  ⟨fullDirect old new,fullDirect_ok old new ht,fullDirect_costs old new ht⟩

end CancerLib.JointLabelDirectTransport
