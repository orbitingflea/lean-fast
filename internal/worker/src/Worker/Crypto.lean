import Lean

namespace LeanFastWorker

open Lean Elab Command Parser Language

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readBE32 (b : ByteArray) (off : Nat) : UInt32 :=
  (b[off]!.toUInt32 <<< 24) |||
  (b[off + 1]!.toUInt32 <<< 16) |||
  (b[off + 2]!.toUInt32 <<< 8) |||
  b[off + 3]!.toUInt32

@[inline] private def pushU32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8
   |>.push (v >>> 16).toUInt8
   |>.push (v >>> 8).toUInt8
   |>.push v.toUInt8

@[inline] private def pushU64BE (b : ByteArray) (v : UInt64) : ByteArray :=
  b.push (v >>> 56).toUInt8
   |>.push (v >>> 48).toUInt8
   |>.push (v >>> 40).toUInt8
   |>.push (v >>> 32).toUInt8
   |>.push (v >>> 24).toUInt8
   |>.push (v >>> 16).toUInt8
   |>.push (v >>> 8).toUInt8
   |>.push v.toUInt8

def sha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let rem := (msg.size + 9) % 64
  let zeroPad := if rem == 0 then 0 else 64 - rem
  let mut padded := ByteArray.emptyWithCapacity (msg.size + 9 + zeroPad)
  padded := padded ++ msg
  padded := padded.push 0x80
  for _ in [0:zeroPad] do
    padded := padded.push 0
  padded := pushU64BE padded bitLen

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  for blk in [0:numBlocks] do
    let base := blk * 64
    let mut w := Array.replicate 64 (0 : UInt32)
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [0:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  let mut out := ByteArray.emptyWithCapacity 32
  out := pushU32BE out h0
  out := pushU32BE out h1
  out := pushU32BE out h2
  out := pushU32BE out h3
  out := pushU32BE out h4
  out := pushU32BE out h5
  out := pushU32BE out h6
  out := pushU32BE out h7
  return out

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def bytesToHex (b : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.emptyWithCapacity (b.size * 2)
  for i in [0:b.size] do
    let v := b[i]!
    chars := chars.push (hexDigit (v >>> 4))
    chars := chars.push (hexDigit (v &&& 0x0f))
  return String.ofList chars.toList

@[inline] def sha256Hex (msg : ByteArray) : String :=
  bytesToHex (sha256 msg)

namespace HashBuf

@[inline] def empty : ByteArray := ByteArray.emptyWithCapacity 128

@[inline] def putByte (buf : ByteArray) (v : UInt8) : ByteArray :=
  buf.push v

@[inline] def putBool (buf : ByteArray) (v : Bool) : ByteArray :=
  buf.push (if v then 1 else 0)

@[inline] def putNat (buf : ByteArray) (n : Nat) : ByteArray :=
  if n < (1 <<< 63) then
    pushU64BE (buf.push 0) n.toUInt64
  else
    let s := toString n |>.toUTF8
    pushU64BE (buf.push 1) s.size.toUInt64 ++ s

@[inline] def putBytes (buf : ByteArray) (b : ByteArray) : ByteArray :=
  pushU64BE buf b.size.toUInt64 ++ b

@[inline] def putRaw32 (buf : ByteArray) (d : ByteArray) : ByteArray :=
  buf ++ d

@[inline] def putStr (buf : ByteArray) (s : String) : ByteArray :=
  putBytes buf s.toUTF8

partial def putName (buf : ByteArray) : Name → ByteArray
  | .anonymous => buf.push 0
  | .str p s => putStr (putName (buf.push 1) p) s
  | .num p n => putNat (putName (buf.push 2) p) n

def putListName (buf : ByteArray) (ns : List Name) : ByteArray := Id.run do
  let mut b := putNat buf ns.length
  for n in ns do
    b := putName b n
  return b

end HashBuf

def parseModuleName (s : String) : Name := Id.run do
  if s.isEmpty then return .anonymous
  let mut acc : Name := .anonymous
  let mut cur : Array Char := #[]
  let mut inGuil := false
  for c in s.toList do
    if inGuil then
      if c == '»' then inGuil := false else cur := cur.push c
    else if c == '«' then
      inGuil := true
    else if c == '.' then
      acc := .str acc (String.ofList cur.toList)
      cur := #[]
    else
      cur := cur.push c
  if !cur.isEmpty || acc != .anonymous then
    acc := .str acc (String.ofList cur.toList)
  return acc

-- `String.toName` splits on `.` inside `«...»` guillemets, turning `"«linter.unusedVariables»"`
-- into a hierarchical option instead of a single quoted segment as Lean's `-D` parser expects.
def parseLeanOptName (s : String) : Name := Id.run do
  if s.isEmpty then return .anonymous
  let pushSeg (acc : Name) (chars : Array Char) (hadGuil : Bool) : Name :=
    let seg := String.ofList chars.toList
    if !hadGuil && !seg.isEmpty && seg.all Char.isDigit then
      match seg.toNat? with
      | some n => .num acc n
      | none => .str acc seg
    else
      .str acc seg
  let mut acc : Name := .anonymous
  let mut cur : Array Char := #[]
  let mut inGuil := false
  let mut hadGuil := false
  for c in s.toList do
    if inGuil then
      if c == '»' then inGuil := false else cur := cur.push c
    else if c == '«' then
      inGuil := true
      hadGuil := true
    else if c == '.' then
      acc := pushSeg acc cur hadGuil
      cur := #[]
      hadGuil := false
    else
      cur := cur.push c
  if !cur.isEmpty || hadGuil || acc != .anonymous then
    acc := pushSeg acc cur hadGuil
  return acc


def hasSubstr (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

def pushUniqueStrings (acc next : Array String) : Array String :=
  next.foldl (fun a s => if a.contains s then a else a.push s) acc

def msgsToLog (msgs : Array Message) : Lean.MessageLog :=
  msgs.foldl (fun log m => log.add m) Lean.MessageLog.empty

end LeanFastWorker
