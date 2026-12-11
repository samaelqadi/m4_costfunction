// M4 first Dafny verification target, for Dafny 4.x.
// Nine retained frozen coefficients; backward unfamiliarity feature removed.
// Exact-real feature-level core; not a verification of Python, geometry or cache.

datatype Features = Features(crawlBase: real, crawlUp: real, crawlDown: real, flyH: real, flyUp: real, flyDown: real, takeoff: real, landing: real, flyHShared: real)

predicate Valid(f: Features) {
  0.0 <= f.crawlBase &&
  0.0 <= f.crawlUp &&
  0.0 <= f.crawlDown &&
  0.0 <= f.flyH &&
  0.0 <= f.flyUp &&
  0.0 <= f.flyDown &&
  0.0 <= f.takeoff &&
  0.0 <= f.landing &&
  0.0 <= f.flyHShared
}

function Cost(f: Features): real {
  1.0 * f.crawlBase +
  3.6800955107383198 * f.crawlUp +
  0.4931611874530956 * f.crawlDown +
  4.031114364130641 * f.flyH +
  5.198919461390942 * f.flyUp +
  4.021114364130641 * f.flyDown +
  3.3206293149596426 * f.takeoff +
  1.8958495755651545 * f.landing +
  3.3429331556028936 * f.flyHShared
}

function Add(a: Features, b: Features): Features {
  Features(a.crawlBase + b.crawlBase,
    a.crawlUp + b.crawlUp,
    a.crawlDown + b.crawlDown,
    a.flyH + b.flyH,
    a.flyUp + b.flyUp,
    a.flyDown + b.flyDown,
    a.takeoff + b.takeoff,
    a.landing + b.landing,
    a.flyHShared + b.flyHShared)
}

method Evaluate(f: Features) returns (c: real)
  requires Valid(f)
  ensures c == Cost(f)
  ensures 0.0 <= c
{
  c := Cost(f);
}

lemma Additive(a: Features, b: Features)
  requires Valid(a) && Valid(b)
  ensures Valid(Add(a,b))
  ensures Cost(Add(a,b)) == Cost(a) + Cost(b)
{
}

function FlatCrawl(d: real): Features {
  Features(d, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
}

lemma FlatCrawlCostsDistance(d: real)
  requires 0.0 <= d
  ensures Cost(FlatCrawl(d)) == d
{}

lemma FlatCrawlCheaperThanLevelFlight(d: real)
  requires 0.0 < d
  ensures Cost(FlatCrawl(d)) < Cost(Features(0.0,0.0,0.0,d,0.0,0.0,0.0,0.0,0.0))
{}

lemma UphillCostsMore(d: real, h1: real, h2: real)
  requires 0.0 <= h1 < h2 <= d
  ensures Cost(Features(d,h1,0.0,0.0,0.0,0.0,0.0,0.0,0.0))
       < Cost(Features(d,h2,0.0,0.0,0.0,0.0,0.0,0.0,0.0))
{
}

// Each flight segment: h >= 0, vertical travel v >= 0.
// Shared horizontal motion is min(h, 1.5*v), exactly as in cost_model.py.
function Shared(h: real, v: real): real {
  if h <= 1.5*v then h else 1.5*v
}

function Flight(h: real, v: real, ascending: bool): Features {
  Features(0.0,0.0,0.0,h-Shared(h,v),
    if ascending then v else 0.0,
    if ascending then 0.0 else v,
    0.0,0.0,Shared(h,v))
}

lemma FlightFeaturesValid(h: real, v: real, ascending: bool)
  requires 0.0 <= h && 0.0 <= v
  ensures Valid(Flight(h,v,ascending))
{
}

lemma IncreasingVerticalFlight(h: real, v1: real, v2: real, ascending: bool)
  requires 0.0 <= h && 0.0 <= v1 < v2
  ensures Cost(Flight(h,v1,ascending)) < Cost(Flight(h,v2,ascending))
{
  if h <= 1.5*v1 {
    assert h <= 1.5*v2;
  } else if h <= 1.5*v2 {
    assert h > 1.5*v1;
  } else {
    assert h > 1.5*v1;
  }
}

lemma AscentCostsMoreThanDescent(h: real, v: real)
  requires 0.0 <= h && 0.0 < v
  ensures Cost(Flight(h,v,true)) > Cost(Flight(h,v,false))
{
}

// Stage 2: executable typed cost core, rational distance certificates and cache.
// The nine retained weights are unchanged. The JSON/ROS adapter is outside this file.
// No assume, axiom, extern or verification bypass is used.

datatype Band = Band(lo: real, hi: real)
function Max0(x: real): real { if x >= 0.0 then x else 0.0 }
function AbsR(x: real): real { if x >= 0.0 then x else -x }
predicate Ordered(b: Band) { 0.0 <= b.lo <= b.hi }
function PlusBand(a: Band, b: Band): Band { Band(a.lo+b.lo, a.hi+b.hi) }

// Small arithmetic facts, separated from recursive and datatype reasoning.
lemma {:isolate_assertions} MulNonnegative(a: real, b: real)
  requires 0.0 <= a && 0.0 <= b
  ensures 0.0 <= a*b
{}

lemma {:isolate_assertions} MulPositive(a: real, b: real)
  requires 0.0 < a && 0.0 < b
  ensures 0.0 < a*b
{}

lemma {:isolate_assertions} MulMonotone(a: real, b: real, k: real)
  requires a <= b && 0.0 <= k
  ensures a*k <= b*k
{
  MulNonnegative(b-a,k);
  assert (b-a)*k == b*k-a*k;
}

lemma ScaleOrdered(b: Band, f: real)
  requires Ordered(b) && 0.0 <= f
  ensures 0.0 <= b.lo*f <= b.hi*f
{
  MulNonnegative(b.lo,f);
  MulMonotone(b.lo,b.hi,f);
}

lemma ScaleEnclosed(b: Band, x: real, f: real)
  requires Ordered(b) && b.lo <= x <= b.hi && 0.0 <= f
  ensures 0.0 <= b.lo*f <= x*f <= b.hi*f
{
  MulNonnegative(b.lo,f);
  MulMonotone(b.lo,x,f);
  MulMonotone(x,b.hi,f);
}

lemma AddEnclosed(a: Band, b: Band, x: real, y: real)
  requires a.lo <= x <= a.hi && b.lo <= y <= b.hi
  ensures PlusBand(a,b).lo <= x+y <= PlusBand(a,b).hi
{}

// Fixed, terminating bisection. Runtime real values are rational numbers.
// Its postconditions are checked by a separate induction lemma below.
opaque function Bisect(q: real, lo: real, hi: real, steps: nat): Band
  decreases steps
{
  if steps == 0 then Band(lo,hi)
  else if q == lo*lo then Band(lo,lo)
  else if q == hi*hi then Band(hi,hi)
  else
    var mid := (lo+hi)/2.0;
    if mid*mid <= q then Bisect(q,mid,hi,steps-1)
    else Bisect(q,lo,mid,steps-1)
}

// Reveal exactly one recursive equation away from the nonlinear induction proof.
lemma {:induction false} BisectUnfold(q: real, lo: real, hi: real, steps: nat)
  ensures Bisect(q,lo,hi,steps) ==
    (if steps == 0 then Band(lo,hi)
     else if q == lo*lo then Band(lo,lo)
     else if q == hi*hi then Band(hi,hi)
     else if ((lo+hi)/2.0)*((lo+hi)/2.0) <= q
       then Bisect(q,(lo+hi)/2.0,hi,steps-1)
       else Bisect(q,lo,(lo+hi)/2.0,steps-1))
{
  reveal Bisect();
}

lemma {:induction false} {:isolate_assertions} BisectCertificate(q: real, lo: real, hi: real, steps: nat)
  requires 0.0 <= lo <= hi
  requires lo*lo <= q <= hi*hi
  ensures Ordered(Bisect(q,lo,hi,steps))
  ensures Bisect(q,lo,hi,steps).lo * Bisect(q,lo,hi,steps).lo <= q
  ensures q <= Bisect(q,lo,hi,steps).hi * Bisect(q,lo,hi,steps).hi
  decreases steps
{
  BisectUnfold(q,lo,hi,steps);
  if steps == 0 {
    assert Bisect(q,lo,hi,steps) == Band(lo,hi);
  } else if q == lo*lo {
    assert Bisect(q,lo,hi,steps) == Band(lo,lo);
  } else if q == hi*hi {
    assert Bisect(q,lo,hi,steps) == Band(hi,hi);
  } else {
    var mid := (lo+hi)/2.0;
    assert 0.0 <= lo <= mid <= hi;
    if mid*mid <= q {
      assert Bisect(q,lo,hi,steps) == Bisect(q,mid,hi,steps-1);
      BisectCertificate(q,mid,hi,steps-1);
    } else {
      assert q < mid*mid;
      assert Bisect(q,lo,hi,steps) == Bisect(q,lo,mid,steps-1);
      BisectCertificate(q,lo,mid,steps-1);
    }
  }
}

// Isolate strict multiplication and order, rather than distribute a product
// containing both a sum and a difference in the caller.
lemma {:isolate_assertions} MulStrict(a: real, b: real, k: real)
  requires a < b && 0.0 < k
  ensures a*k < b*k
{}

lemma SquareOrder(a: real, b: real)
  requires 0.0 <= a && 0.0 <= b && a*a <= b*b
  ensures a <= b
{
  if a > b {
    MulMonotone(b,a,b);
    MulStrict(b,a,a);
    assert b*a == a*b;
    assert b*b <= b*a < a*a;
    assert false;
  }
}

lemma RootEnclosed(q: real, lo: real, hi: real, steps: nat, root: real)
  requires 0.0 <= lo <= hi && lo*lo <= q <= hi*hi
  requires 0.0 <= root && root*root == q
  ensures Bisect(q,lo,hi,steps).lo <= root <= Bisect(q,lo,hi,steps).hi
{
  BisectCertificate(q,lo,hi,steps);
  var b := Bisect(q,lo,hi,steps);
  SquareOrder(b.lo,root);
  SquareOrder(root,b.hi);
}

opaque function RootBand(q: real): Band { Bisect(q,0.0,1000000.0,80) }
lemma RootBandCertificate(q: real)
  requires 0.0 <= q <= 1000000000000.0
  ensures Ordered(RootBand(q))
  ensures RootBand(q).lo*RootBand(q).lo <= q <= RootBand(q).hi*RootBand(q).hi
{
  reveal RootBand();
  BisectCertificate(q,0.0,1000000.0,80);
}

lemma RootBandEnclosed(q: real, root: real)
  requires 0.0 <= q <= 1000000000000.0
  requires 0.0 <= root && root*root == q
  ensures RootBand(q).lo <= root <= RootBand(q).hi
{
  reveal RootBand();
  RootEnclosed(q,0.0,1000000.0,80,root);
}

// Typed provisional adapter. Unknown movement modes cannot be constructed.
// Traversal history is not a cost dependency. Only validated movements are priceable.
datatype Move = Crawl | Takeoff | Fly | Land | FlyBypass
datatype Piece = Piece(refId: string, fraction: real, backward: bool, stepHeight: real)
datatype Leg = Leg(dx: real, dy: real, dz: real, pieces: seq<Piece>)
datatype Request = Request(edgeId: string, movement: Move, feasible: bool, bypass: bool, legs: seq<Leg>)

function HorizontalSquare(l: Leg): real { l.dx*l.dx + l.dy*l.dy }
function LengthSquare(l: Leg): real { HorizontalSquare(l)+l.dz*l.dz }
function Fractions(ps: seq<Piece>): real
  decreases |ps|
{ if |ps| == 0 then 0.0 else ps[0].fraction + Fractions(ps[1..]) }

predicate ValidPiece(p: Piece, m: Move) {
  |p.refId| > 0 && 0.0 < p.fraction <= 1.0 &&
  p.stepHeight >= 0.0 &&
  (m != Crawl || p.stepHeight == 0.0) &&
  (m == Crawl || !p.backward)
}
predicate ValidLeg(l: Leg, m: Move) {
  0.0 <= HorizontalSquare(l) &&
  0.0 <= LengthSquare(l) <= 1000000000000.0 &&
  HorizontalSquare(l) <= LengthSquare(l) &&
  (m != Crawl || HorizontalSquare(l) > 0.0 || l.dz == 0.0) &&
  |l.pieces| > 0 && Fractions(l.pieces) == 1.0 &&
  (forall i | 0 <= i < |l.pieces| :: ValidPiece(l.pieces[i],m))
}
predicate ValidRequest(r: Request) {
  |r.edgeId| > 0 && r.feasible && |r.legs| > 0 &&
  (r.movement == Crawl || r.bypass) &&
  (forall i | 0 <= i < |r.legs| :: ValidLeg(r.legs[i],r.movement)) &&
  ((r.movement != Fly && r.movement != FlyBypass) ||
    (exists i | 0 <= i < |r.legs| :: LengthSquare(r.legs[i]) > 0.0))
}

function CrawlFeatures(length: real, z: real): Features {
  Features(Max0(length-Max0(-z)), Max0(z), Max0(-z), 0.0,0.0,0.0,0.0,0.0,0.0)
}
opaque function PieceCost(m: Move, horizontal: real, length: real, z: real): real {
  if m == Crawl then Cost(CrawlFeatures(length,z))
  else Cost(Flight(horizontal,AbsR(z),z >= 0.0))
}
lemma PieceCostNonnegative(m: Move, h: real, l: real, z: real)
  requires 0.0 <= h && 0.0 <= l
  ensures 0.0 <= PieceCost(m,h,l,z)
{
  reveal PieceCost();
  if m == Crawl {
    assert Valid(CrawlFeatures(l,z));
  } else {
    FlightFeaturesValid(h,AbsR(z),z >= 0.0);
  }
}
lemma PieceCostMonotone(m: Move, h1: real, h2: real, l1: real, l2: real, z: real)
  requires 0.0 <= h1 <= h2 && 0.0 <= l1 <= l2
  ensures PieceCost(m,h1,l1,z) <= PieceCost(m,h2,l2,z)
{
  reveal PieceCost();
  if m == Crawl {
    assert Max0(l1-Max0(-z)) <= Max0(l2-Max0(-z));
  } else {
    var v := AbsR(z);
    if h2 <= 1.5*v {
      assert h1 <= 1.5*v;
    } else if h1 <= 1.5*v {
      assert h2 >= 1.5*v;
    } else {
      assert h2 >= 1.5*v;
    }
  }
}

// One canonical cost-at-distance expression for the interval implementation
// AND its exact mathematical specification. The two distance arguments are
// independent real quantities; the feature formula itself is unchanged.
opaque function PieceAtRoots(m: Move, l: Leg, p: Piece, h: real, d: real): (c: real)
  ensures c == PieceCost(m,h*p.fraction,d*p.fraction,l.dz*p.fraction)
{
  PieceCost(m,h*p.fraction,d*p.fraction,l.dz*p.fraction)
}

// Prove monotonicity on exactly the function that the interval calls.
// No aliases for cost intervals or nested endpoint equality contracts.
lemma {:induction false} PieceAtRootsMonotone(m: Move, l: Leg, p: Piece,
    h1: real, h2: real, d1: real, d2: real)
  requires ValidPiece(p,m)
  requires 0.0 <= h1 <= h2 && 0.0 <= d1 <= d2
  ensures PieceAtRoots(m,l,p,h1,d1) <= PieceAtRoots(m,l,p,h2,d2)
{
  MulNonnegative(h1,p.fraction);
  MulNonnegative(d1,p.fraction);
  MulMonotone(h1,h2,p.fraction);
  MulMonotone(d1,d2,p.fraction);
  calc {
    PieceAtRoots(m,l,p,h1,d1);
    == { reveal PieceAtRoots(); }
    PieceCost(m,h1*p.fraction,d1*p.fraction,l.dz*p.fraction);
    <= { PieceCostMonotone(m,h1*p.fraction,h2*p.fraction,d1*p.fraction,d2*p.fraction,
           l.dz*p.fraction); }
    PieceCost(m,h2*p.fraction,d2*p.fraction,l.dz*p.fraction);
    == { reveal PieceAtRoots(); }
    PieceAtRoots(m,l,p,h2,d2);
  }
}

lemma {:induction false} PieceAtRootsNonnegative(m: Move, l: Leg, p: Piece,
    h: real, d: real)
  requires ValidPiece(p,m) && 0.0 <= h && 0.0 <= d
  ensures 0.0 <= PieceAtRoots(m,l,p,h,d)
{
  MulNonnegative(h,p.fraction);
  MulNonnegative(d,p.fraction);
  calc {
    0.0;
    <= { PieceCostNonnegative(m,h*p.fraction,d*p.fraction,l.dz*p.fraction); }
    PieceCost(m,h*p.fraction,d*p.fraction,l.dz*p.fraction);
    == { reveal PieceAtRoots(); }
    PieceAtRoots(m,l,p,h,d);
  }
}

// The original endpoint expressions are now definitional, not an extra
// theorem that needs to connect two nested opaque constructors.
function PieceBand(m: Move, l: Leg, p: Piece): Band {
  var hb := RootBand(HorizontalSquare(l));
  var db := RootBand(LengthSquare(l));
  Band(PieceAtRoots(m,l,p,hb.lo,db.lo), PieceAtRoots(m,l,p,hb.hi,db.hi))
}

// Cost is independent of traversal direction flag for the same physical geometry.
lemma {:isolate_assertions} CrawlDirectionNeutral(l: Leg, p: Piece, q: Piece)
  requires p.fraction == q.fraction
  ensures PieceBand(Crawl,l,p) == PieceBand(Crawl,l,q)
{
  reveal PieceAtRoots();
}

lemma {:induction false} PieceBandSound(m: Move, l: Leg, p: Piece)
  requires ValidLeg(l,m) && ValidPiece(p,m)
  ensures Ordered(PieceBand(m,l,p))
{
  RootBandCertificate(HorizontalSquare(l));
  RootBandCertificate(LengthSquare(l));
  var hb := RootBand(HorizontalSquare(l));
  var db := RootBand(LengthSquare(l));
  PieceAtRootsNonnegative(m,l,p,hb.lo,db.lo);
  PieceAtRootsMonotone(m,l,p,hb.lo,hb.hi,db.lo,db.hi);
  assert PieceBand(m,l,p).lo == PieceAtRoots(m,l,p,hb.lo,db.lo);
  assert PieceBand(m,l,p).hi == PieceAtRoots(m,l,p,hb.hi,db.hi);
}

lemma {:induction false} PieceBandEncloses(m: Move, l: Leg, p: Piece, h: real, d: real)
  requires ValidLeg(l,m) && ValidPiece(p,m)
  requires 0.0 <= h && h*h == HorizontalSquare(l)
  requires 0.0 <= d && d*d == LengthSquare(l)
  ensures PieceBand(m,l,p).lo <= PieceAtRoots(m,l,p,h,d) <= PieceBand(m,l,p).hi
{
  RootBandCertificate(HorizontalSquare(l));
  RootBandCertificate(LengthSquare(l));
  RootBandEnclosed(HorizontalSquare(l),h);
  RootBandEnclosed(LengthSquare(l),d);
  var hb := RootBand(HorizontalSquare(l));
  var db := RootBand(LengthSquare(l));
  PieceAtRootsMonotone(m,l,p,hb.lo,h,db.lo,d);
  PieceAtRootsMonotone(m,l,p,h,hb.hi,d,db.hi);
  assert PieceBand(m,l,p).lo == PieceAtRoots(m,l,p,hb.lo,db.lo);
  assert PieceBand(m,l,p).hi == PieceAtRoots(m,l,p,hb.hi,db.hi);
}

function PiecesBand(m: Move, l: Leg, ps: seq<Piece>): Band
  decreases |ps|
{ if |ps| == 0 then Band(0.0,0.0) else PlusBand(PieceBand(m,l,ps[0]),PiecesBand(m,l,ps[1..])) }
lemma PiecesOrdered(m: Move, l: Leg, ps: seq<Piece>)
  requires ValidLeg(l,m)
  requires forall i | 0 <= i < |ps| :: ValidPiece(ps[i],m)
  ensures Ordered(PiecesBand(m,l,ps))
  decreases |ps|
{
  if |ps| > 0 {
    PieceBandSound(m,l,ps[0]);
    assert forall i | 0 <= i < |ps[1..]| :: ValidPiece(ps[1..][i],m);
    PiecesOrdered(m,l,ps[1..]);
  }
}
function LegsBand(m: Move, ls: seq<Leg>): Band
  decreases |ls|
{ if |ls| == 0 then Band(0.0,0.0) else PlusBand(PiecesBand(m,ls[0],ls[0].pieces),LegsBand(m,ls[1..])) }
lemma LegsOrdered(m: Move, ls: seq<Leg>)
  requires forall i | 0 <= i < |ls| :: ValidLeg(ls[i],m)
  ensures Ordered(LegsBand(m,ls))
  decreases |ls|
{
  if |ls| > 0 {
    PiecesOrdered(m,ls[0],ls[0].pieces);
    assert forall i | 0 <= i < |ls[1..]| :: ValidLeg(ls[1..][i],m);
    LegsOrdered(m,ls[1..]);
  }
}
function TransitionCost(m: Move): real {
  (if m == Takeoff || m == FlyBypass then 3.3206293149596426 else 0.0) +
  (if m == Land || m == FlyBypass then 1.8958495755651545 else 0.0)
}
function FreshBand(r: Request): Band {
  var v := TransitionCost(r.movement);
  PlusBand(LegsBand(r.movement,r.legs),Band(v,v))
}
lemma FreshOrdered(r: Request)
  requires ValidRequest(r)
  ensures Ordered(FreshBand(r))
{
  LegsOrdered(r.movement,r.legs);
  assert 0.0 <= TransitionCost(r.movement);
}

// Exact route specification, kept independent from the bisection implementation.
// Distances are mathematical witnesses, not additional runtime inputs.
datatype TrueLengths = TrueLengths(horizontal: real, length: real)
predicate ExactLengths(l: Leg, t: TrueLengths) {
  0.0 <= t.horizontal && t.horizontal*t.horizontal == HorizontalSquare(l) &&
  0.0 <= t.length && t.length*t.length == LengthSquare(l)
}
opaque function ExactPiece(m: Move, l: Leg, p: Piece, t: TrueLengths): real {
  PieceAtRoots(m,l,p,t.horizontal,t.length)
}
lemma ExactPieceUnfold(m: Move, l: Leg, p: Piece, t: TrueLengths)
  ensures ExactPiece(m,l,p,t) == PieceAtRoots(m,l,p,t.horizontal,t.length)
{
  reveal ExactPiece();
}
lemma ExactPieceEnclosed(m: Move, l: Leg, p: Piece, t: TrueLengths)
  requires ValidLeg(l,m) && ValidPiece(p,m) && ExactLengths(l,t)
  ensures PieceBand(m,l,p).lo <= ExactPiece(m,l,p,t) <= PieceBand(m,l,p).hi
{
  PieceBandEncloses(m,l,p,t.horizontal,t.length);
  ExactPieceUnfold(m,l,p,t);
}
function ExactPieces(m: Move, l: Leg, ps: seq<Piece>, t: TrueLengths): real
  decreases |ps|
{ if |ps| == 0 then 0.0 else ExactPiece(m,l,ps[0],t)+ExactPieces(m,l,ps[1..],t) }
lemma {:induction false} {:isolate_assertions} PiecesEnclose(m: Move, l: Leg, ps: seq<Piece>, t: TrueLengths)
  requires ValidLeg(l,m) && ExactLengths(l,t)
  requires forall i | 0 <= i < |ps| :: ValidPiece(ps[i],m)
  ensures PiecesBand(m,l,ps).lo <= ExactPieces(m,l,ps,t) <= PiecesBand(m,l,ps).hi
  decreases |ps|
{
  if |ps| == 0 {
    assert PiecesBand(m,l,ps) == Band(0.0,0.0);
    assert ExactPieces(m,l,ps,t) == 0.0;
  } else {
    var p := ps[0];
    var tail := ps[1..];
    assert ValidPiece(p,m);
    assert forall i | 0 <= i < |tail| :: ValidPiece(tail[i],m) by {
      forall i | 0 <= i < |tail|
        ensures ValidPiece(tail[i],m)
      {
        assert tail[i] == ps[i+1];
        assert ValidPiece(ps[i+1],m);
      }
    }
    ExactPieceEnclosed(m,l,p,t);
    var first := PieceBand(m,l,p);
    var x := ExactPiece(m,l,p,t);
    assert first.lo <= x <= first.hi;
    PiecesEnclose(m,l,tail,t);
    var rest := PiecesBand(m,l,tail);
    var y := ExactPieces(m,l,tail,t);
    assert rest.lo <= y <= rest.hi;
    AddEnclosed(first,rest,x,y);
    assert PiecesBand(m,l,ps) == PlusBand(first,rest);
    assert ExactPieces(m,l,ps,t) == x+y;
  }
}
function ExactLegs(m: Move, ls: seq<Leg>, ts: seq<TrueLengths>): real
  requires |ls| == |ts|
  decreases |ls|
{ if |ls| == 0 then 0.0 else ExactPieces(m,ls[0],ls[0].pieces,ts[0])+ExactLegs(m,ls[1..],ts[1..]) }
lemma LegsEnclose(m: Move, ls: seq<Leg>, ts: seq<TrueLengths>)
  requires |ls| == |ts|
  requires forall i | 0 <= i < |ls| :: ValidLeg(ls[i],m) && ExactLengths(ls[i],ts[i])
  ensures LegsBand(m,ls).lo <= ExactLegs(m,ls,ts) <= LegsBand(m,ls).hi
  decreases |ls|
{
  if |ls| > 0 {
    PiecesEnclose(m,ls[0],ls[0].pieces,ts[0]);
    assert forall i | 0 <= i < |ls[1..]| :: ValidLeg(ls[1..][i],m) && ExactLengths(ls[1..][i],ts[1..][i]);
    LegsEnclose(m,ls[1..],ts[1..]);
  }
}
lemma EdgeEncloses(r: Request, ts: seq<TrueLengths>)
  requires ValidRequest(r) && |r.legs| == |ts|
  requires forall i | 0 <= i < |r.legs| :: ExactLengths(r.legs[i],ts[i])
  ensures FreshBand(r).lo <= ExactLegs(r.movement,r.legs,ts)+TransitionCost(r.movement) <= FreshBand(r).hi
{
  assert forall i | 0 <= i < |r.legs| :: ValidLeg(r.legs[i],r.movement) && ExactLengths(r.legs[i],ts[i]);
  LegsEnclose(r.movement,r.legs,ts);
}

// An accepted interval is narrow enough to certify its midpoint.
function Budget(b: Band): real { 0.000000000001 * (if b.lo >= 1.0 then b.lo else 1.0) }
function Midpoint(b: Band): real { (b.lo+b.hi)/2.0 }
predicate Tight(b: Band) { Ordered(b) && b.hi-b.lo <= 2.0*Budget(b) }
lemma MidpointAccuracy(b: Band, exact: real)
  requires Tight(b) && b.lo <= exact <= b.hi
  ensures AbsR(Midpoint(b)-exact) <= 0.000000000001*(if exact >= 1.0 then exact else 1.0)
{
  assert Budget(b) <= 0.000000000001*(if exact >= 1.0 then exact else 1.0);
  assert -Budget(b) <= Midpoint(b)-exact <= Budget(b);
}

// Conservative total length guard: a bracket straddling the limit rejects.
function TotalUpperLength(ls: seq<Leg>): real
  decreases |ls|
{ if |ls| == 0 then 0.0 else RootBand(LengthSquare(ls[0])).hi + TotalUpperLength(ls[1..]) }

datatype Result = Rejected | Accepted(bounds: Band)
function Price(r: Request): Result {
  if !ValidRequest(r) || TotalUpperLength(r.legs) > 1000000.0 then Rejected
  else var b := FreshBand(r); if Tight(b) then Accepted(b) else Rejected
}
lemma PriceContract(r: Request)
  ensures !ValidRequest(r) ==> Price(r) == Rejected
  ensures Price(r).Accepted? ==> ValidRequest(r) && TotalUpperLength(r.legs) <= 1000000.0 && Tight(Price(r).bounds) && Price(r).bounds == FreshBand(r)
{}

lemma AcceptedAccuracy(r: Request, ts: seq<TrueLengths>)
  requires Price(r).Accepted?
  requires |r.legs| == |ts|
  requires forall i | 0 <= i < |r.legs| :: ExactLengths(r.legs[i],ts[i])
  ensures AbsR(Midpoint(Price(r).bounds)-(ExactLegs(r.movement,r.legs,ts)+TransitionCost(r.movement))) <=
    0.000000000001*(if ExactLegs(r.movement,r.legs,ts)+TransitionCost(r.movement) >= 1.0 then ExactLegs(r.movement,r.legs,ts)+TransitionCost(r.movement) else 1.0)
{
  PriceContract(r);
  EdgeEncloses(r,ts);
  MidpointAccuracy(Price(r).bounds,ExactLegs(r.movement,r.legs,ts)+TransitionCost(r.movement));
}

// Immutable typed cache. Key is the complete resolved request, not an edge ID
// or a hash alone. No traversal history is needed or stored.
// When capacity is reached, clear then insert; no eviction policy is claimed.
ghost predicate CacheOK(c: map<Request,Result>, cap: nat) {
  |c| <= cap && (forall k | k in c :: c[k] == Price(k) && c[k].Accepted?)
}
method CachedPrice(c: map<Request,Result>, cap: nat, r: Request) returns (next: map<Request,Result>, result: Result, hit: bool)
  requires CacheOK(c,cap)
  ensures CacheOK(next,cap)
  ensures result == Price(r)
  ensures hit <==> r in c
  ensures result.Rejected? ==> next == c
  ensures hit ==> next == c
{
  if r in c {
    assert c[r] == Price(r);
    return c,c[r],true;
  }
  result := Price(r);
  hit := false;
  if result.Rejected? || cap == 0 {
    next := c;
  } else if |c| < cap {
    next := c[r := result];
    assert next.Keys == c.Keys + {r};
    assert |next| <= |c|+1;
    assert forall k | k in next :: next[k] == Price(k) && next[k].Accepted?;
  } else {
    next := map[r := result];
    assert forall k | k in next :: next[k] == Price(k) && next[k].Accepted?;
  }
}

// Snapshot ordering predicate for a single mission. Exact snapshot content and
// graph/map reference resolution are still responsibilities of the final adapter.
datatype Stamp = Stamp(graphVersion: nat, mapVersion: nat, timestamp: real)
predicate Consistent(previous: Stamp, incoming: Stamp, mapVersion: nat, mapTime: real) {
  incoming.graphVersion >= previous.graphVersion && incoming.mapVersion >= previous.mapVersion &&
  incoming.timestamp >= previous.timestamp && incoming.timestamp >= 0.0 &&
  incoming.mapVersion == mapVersion && incoming.timestamp == mapTime
}
lemma RejectStale(previous: Stamp, incoming: Stamp, mv: nat, mt: real)
  requires incoming.graphVersion < previous.graphVersion || incoming.mapVersion < previous.mapVersion || incoming.timestamp < previous.timestamp || incoming.mapVersion != mv || incoming.timestamp != mt
  ensures !Consistent(previous,incoming,mv,mt)
{}

// Cost-only update interface. Revision metadata is not a weighted graph.
// Graph version is the ordering key PER EDGE within one mission. The map
// version and time are validated per edge, not against unrelated edges.
// Keep revision records even when the calculation cache is cleared.
datatype EdgeRevision = EdgeRevision(stamp: Stamp, request: Request, conflicted: bool)
datatype State = State(revisions: map<string,EdgeRevision>, entries: map<Request,Result>)
datatype WithdrawalReason = Infeasible | Unpriceable | ConflictingRevision
datatype CostUpdate = IgnoreUpdate |
  WithdrawWeight(edgeId: string, revision: Stamp, reason: WithdrawalReason) |
  PublishWeight(edgeId: string, revision: Stamp, bounds: Band)
datatype UpdateAction = IgnoreIncoming | ConflictIncoming | PriceIncoming

predicate EnvelopeOK(incoming: Stamp, mv: nat, mt: real, r: Request) {
  |r.edgeId| > 0 && incoming.timestamp >= 0.0 &&
  incoming.mapVersion == mv && incoming.timestamp == mt
}
function ActionFor(rs: map<string,EdgeRevision>, incoming: Stamp, mv: nat, mt: real, r: Request): UpdateAction {
  if !EnvelopeOK(incoming,mv,mt,r) then IgnoreIncoming
  else if r.edgeId !in rs then PriceIncoming
  else
    var prior := rs[r.edgeId];
    if incoming.graphVersion < prior.stamp.graphVersion then IgnoreIncoming
    else if incoming.graphVersion == prior.stamp.graphVersion then
      if prior.conflicted || incoming != prior.stamp || r != prior.request then ConflictIncoming
      else PriceIncoming
    else if !Consistent(prior.stamp,incoming,mv,mt) then IgnoreIncoming
    else PriceIncoming
}

method {:isolate_assertions} ApplyStamped(previous: State, cap: nat, incoming: Stamp, mv: nat, mt: real, r: Request)
  returns (next: State, update: CostUpdate, hit: bool)
  requires CacheOK(previous.entries,cap)
  ensures CacheOK(next.entries,cap)
  ensures update.IgnoreUpdate? <==> ActionFor(previous.revisions,incoming,mv,mt,r) == IgnoreIncoming
  ensures update.IgnoreUpdate? ==> next == previous && !hit
  ensures !update.IgnoreUpdate? ==> update.edgeId == r.edgeId && update.revision.graphVersion == incoming.graphVersion
  ensures !update.IgnoreUpdate? ==> r.edgeId in next.revisions
  ensures ActionFor(previous.revisions,incoming,mv,mt,r) == ConflictIncoming ==>
    r.edgeId in previous.revisions && update.WithdrawWeight? && update.reason == ConflictingRevision &&
    update.revision == previous.revisions[r.edgeId].stamp &&
    next.revisions == previous.revisions[r.edgeId := EdgeRevision(previous.revisions[r.edgeId].stamp,previous.revisions[r.edgeId].request,true)]
  ensures ActionFor(previous.revisions,incoming,mv,mt,r) == PriceIncoming ==>
    next.revisions == previous.revisions[r.edgeId := EdgeRevision(incoming,r,false)] && update.revision == incoming
  ensures ActionFor(previous.revisions,incoming,mv,mt,r) == PriceIncoming && !r.feasible ==>
    update.WithdrawWeight? && update.reason == Infeasible
  ensures ActionFor(previous.revisions,incoming,mv,mt,r) == PriceIncoming && r.feasible && Price(r).Rejected? ==>
    update.WithdrawWeight? && update.reason == Unpriceable
  ensures update.WithdrawWeight? ==> next.entries == previous.entries && !hit
  ensures update.PublishWeight? ==> ActionFor(previous.revisions,incoming,mv,mt,r) == PriceIncoming && r.feasible && Price(r).Accepted? && update.bounds == Price(r).bounds
  ensures ActionFor(previous.revisions,incoming,mv,mt,r) == PriceIncoming && Price(r).Accepted? ==> update.PublishWeight?
  ensures hit ==> update.PublishWeight?
  ensures forall e | e in previous.revisions && e != r.edgeId :: e in next.revisions && next.revisions[e] == previous.revisions[e]
  ensures r.edgeId in previous.revisions ==> r.edgeId in next.revisions && next.revisions[r.edgeId].stamp.graphVersion >= previous.revisions[r.edgeId].stamp.graphVersion
  ensures r.edgeId in previous.revisions && previous.revisions[r.edgeId].conflicted && incoming.graphVersion <= previous.revisions[r.edgeId].stamp.graphVersion ==> !update.PublishWeight?
{
  var action := ActionFor(previous.revisions,incoming,mv,mt,r);
  if action == IgnoreIncoming {
    return previous,IgnoreUpdate,false;
  }
  if action == ConflictIncoming {
    assert r.edgeId in previous.revisions;
    var prior := previous.revisions[r.edgeId];
    assert prior.stamp.graphVersion == incoming.graphVersion;
    var marked := previous.revisions[r.edgeId := EdgeRevision(prior.stamp,prior.request,true)];
    return State(marked,previous.entries),WithdrawWeight(r.edgeId,prior.stamp,ConflictingRevision),false;
  }
  assert action == PriceIncoming;
  var revisions := previous.revisions[r.edgeId := EdgeRevision(incoming,r,false)];
  if !r.feasible {
    PriceContract(r);
    assert !ValidRequest(r);
    return State(revisions,previous.entries),WithdrawWeight(r.edgeId,incoming,Infeasible),false;
  }
  var updated, value, found := CachedPrice(previous.entries,cap,r);
  if value.Rejected? {
    return State(revisions,updated),WithdrawWeight(r.edgeId,incoming,Unpriceable),false;
  }
  PriceContract(r);
  return State(revisions,updated),PublishWeight(r.edgeId,incoming,value.bounds),found;
}

method Main() {
  var forward := Request("forward",Crawl,true,false,[Leg(3.0,4.0,0.0,[Piece("corridor",1.0,false,0.0)])]);
  var reverse := Request("reverse",Crawl,true,false,[Leg(-3.0,-4.0,0.0,[Piece("corridor",1.0,true,0.0)])]);
  var flight := Request("flight",FlyBypass,true,true,[Leg(0.0,0.0,0.5,[Piece("air",1.0,false,0.0)]),Leg(2.0,0.0,0.0,[Piece("air",1.0,false,0.0)]),Leg(0.0,0.0,-0.5,[Piece("air",1.0,false,0.0)])]);
  var step := Request("step",Crawl,true,false,[Leg(1.0,0.0,0.01,[Piece("step",1.0,false,0.01)])]);
  var empty: map<Request,Result> := map[];
  assert CacheOK(empty,2);
  var cache, a, hit := CachedPrice(empty,2,forward);
  var cache2, b, hit2 := CachedPrice(cache,2,forward);
  print "forward: ", a, "\nrepeated: ", b, " hit=", hit2, "\n";
  print "reverse: ", Price(reverse), "\nflight: ", Price(flight), "\nstep: ", Price(step), "\n";
  if !a.Accepted? || a != b || !hit2 || Price(reverse) != a || !Price(flight).Accepted? || !Price(step).Rejected? {
    print "FAIL base movement regression\n"; return;
  }
  // Equal geometry and elevation direction: backward is not an extra cost.
  var uphillF := Request("upF",Crawl,true,false,[Leg(3.0,4.0,2.0,[Piece("section",1.0,false,0.0)])]);
  var uphillB := Request("upB",Crawl,true,false,[Leg(3.0,4.0,2.0,[Piece("section",1.0,true,0.0)])]);
  var downhillF := Request("downF",Crawl,true,false,[Leg(3.0,4.0,-2.0,[Piece("section",1.0,false,0.0)])]);
  var downhillB := Request("downB",Crawl,true,false,[Leg(3.0,4.0,-2.0,[Piece("section",1.0,true,0.0)])]);
  if !Price(uphillF).Accepted? || Price(uphillF) != Price(uphillB) || !Price(downhillF).Accepted? || Price(downhillF) != Price(downhillB) {
    print "FAIL crawl direction neutrality\n"; return;
  }
  print "CRAWL DIRECTION REGRESSION PASSED\n";
  RunUpdateRegression();
}


// Runtime regression for cost interface only. No graph or planner is created.
function TestStamp(v: nat): Stamp { Stamp(v,v,v as real) }
method TestApply(s: State, v: nat, r: Request) returns (n: State, u: CostUpdate, h: bool)
  requires CacheOK(s.entries,4)
  ensures CacheOK(n.entries,4)
{
  n,u,h := ApplyStamped(s,4,TestStamp(v),v,v as real,r);
}
method RunUpdateRegression() {
  var p := Piece("section",1.0,false,0.0);
  var good := Request("E1",Crawl,true,false,[Leg(3.0,4.0,0.0,[p])]);
  var blocked := Request("E1",Crawl,false,false,[]);
  var restored := Request("E1",Crawl,true,false,[Leg(6.0,8.0,0.0,[p])]);
  var bGood := Request("E2",Crawl,true,false,[Leg(1.0,0.0,0.0,[p])]);
  var invalid := Request("E1",Crawl,true,false,[]);
  var unidentified := Request("",Crawl,false,false,[]);
  var s := State(map[],map[]);
  assert CacheOK(s.entries,4);
  var s1,u1,h1 := TestApply(s,1,good);
  if !u1.PublishWeight? || h1 { print "FAIL initial price\n"; return; }
  var s2,u2,h2 := TestApply(s1,1,good);
  if u2 != u1 || !h2 { print "FAIL exact repeat\n"; return; }
  var s3,u3,h3 := TestApply(s2,2,blocked);
  if !u3.WithdrawWeight? || u3.reason != Infeasible || h3 || s3.entries != s2.entries { print "FAIL withdrawal\n"; return; }
  var s4,u4,h4 := TestApply(s3,2,good);
  if !u4.WithdrawWeight? || u4.reason != ConflictingRevision || h4 { print "FAIL same revision conflict\n"; return; }
  var s5,u5,h5 := TestApply(s4,2,blocked);
  if u5 != u4 || h5 { print "FAIL conflict latch\n"; return; }
  var s6,u6,h6 := TestApply(s5,1,good);
  if !u6.IgnoreUpdate? || h6 || s6 != s5 { print "FAIL stale replay\n"; return; }
  var s7,u7,h7 := TestApply(s6,3,restored);
  if !u7.PublishWeight? || h7 || u7.bounds.lo <= u1.bounds.hi { print "FAIL newer recovery\n"; return; }
  // Independent edge ordering: A1, B3, A2 withdrawal.
  var a1,au1,ah1 := TestApply(s,1,good);
  var b3,bu3,bh3 := TestApply(a1,3,bGood);
  if !au1.PublishWeight? || !bu3.PublishWeight? { print "FAIL independent initial prices\n"; return; }
  var a2,au2,ah2 := TestApply(b3,2,blocked);
  if !au2.WithdrawWeight? || au2.reason != Infeasible || ah2 { print "FAIL cross-edge withdrawal\n"; return; }
  if "E2" !in a2.revisions || "E2" !in b3.revisions || a2.revisions["E2"] != b3.revisions["E2"] { print "FAIL unrelated edge changed\n"; return; }
  // Reverse conflict order, including same graph version with altered metadata.
  var cf,cu,ch := TestApply(a1,1,blocked);
  if !cu.WithdrawWeight? || cu.reason != ConflictingRevision || ch { print "FAIL reverse conflict\n"; return; }
  var cf2,cu2,ch2 := ApplyStamped(cf,4,Stamp(1,2,2.0),2,2.0,good);
  if cu2 != cu || ch2 { print "FAIL metadata conflict replay\n"; return; }
  var iv,iu,ih := TestApply(s7,4,invalid);
  if !iu.WithdrawWeight? || iu.reason != Unpriceable || ih { print "FAIL invalid geometry\n"; return; }
  var un,uu,uh := TestApply(iv,5,unidentified);
  if !uu.IgnoreUpdate? || uh || un != iv { print "FAIL unidentified request\n"; return; }
  var rc,ru,rh := TestApply(un,5,good);
  if !ru.PublishWeight? || !rh || ru.bounds != u1.bounds { print "FAIL safe cached recovery\n"; return; }
  print "COST UPDATE REGRESSION PASSED\n";
}
