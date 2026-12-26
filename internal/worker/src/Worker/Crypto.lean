import Lean

namespace LeanFastWorker

open Lean Elab Command Parser Language

@[inline] private def pushU64BE (b : ByteArray) (v : UInt64) : ByteArray :=
  b.push (v >>> 56).toUInt8
   |>.push (v >>> 48).toUInt8
   |>.push (v >>> 40).toUInt8
   |>.push (v >>> 32).toUInt8
   |>.push (v >>> 24).toUInt8
   |>.push (v >>> 16).toUInt8
   |>.push (v >>> 8).toUInt8
   |>.push v.toUInt8

@[extern "lean_fast_sha256"]
opaque sha256 (msg : @& ByteArray) : ByteArray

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
