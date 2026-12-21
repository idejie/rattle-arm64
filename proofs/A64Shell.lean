import A64Function
namespace A64.Data

/-- Layout-independent block signatures. Branch displacements are resolved
    by the extractor. Tokens above the A64 word range name loops and stubs. -/
def loopToken (i : Nat) := 2^32 + i
def mallocToken := 2^33
def callocToken := 2^33+1
def clearToken := 2^33+2
def freeToken := 2^33+3
def tailFreeToken := 2^33+4

def restores := [0xa9447bfd,0xa9434ff4,0xa94257f6,0xa9415ff8,0xa8c567fa]

def prefixCode : List Nat :=
  [0xa9bb67fa,0xa9015ff8,0xa90257f6,0xa9034ff4,0xa9047bfd,0xf100083f,0x54000002] ++
  restores ++ [0xd65f03c0,0xaa0103f6,0xaa0003f3,0xf100203f,0x54000002,
   0xd2800008,0xd2800015,0x92800017,0x6f07e7e0,0x927df2c8,0x6f00e401,
   0x91008269,0xaa0803ea,0x6f00e405,0x6f00e406,0x6f00e407,0x6f07e7e2,
   0x6f07e7e3,0x6f07e7e4,loopToken 0] ++ horizontal ++
  [0xeb0802df,0x54000000,0xcb0802c9,0x8b080e68,loopToken 1,0xd37df2c8,
   0xf100051f,0x9a9f8500,mallocToken,0xb4000000,0xaa0003f4,0xca1702b7,
   0x2a1703fa,0xd360fee8,0xeb08035f,0x9a888348,0xd350fd09,0xf100013f,
   0xfa560102,0x54000003]

def groupWidth (i : Nat) (scatter : Bool) :=
  if i = 0 ∨ i = 5 ∨ i = 6 then (if scatter then 5 else 6)
  else if scatter then 3 else 5

def scheduleCode (i : Nat) (scatter : Bool) : List Nat :=
  let k := groupWidth i scatter
  let len := if i ≥ 6 then 24 else 23
  let src := 19+i%2
  let idx := if k = 3 then 9 else 10
  let tail := if k = 3 then 10 else 9
  let t := 2+i*5+(if scatter then 3 else 0)
  let cmp := 0xf100001f + k*1024 + tail*32
  [0xd2800000+idx] ++
  (if !scatter && (i == 0 || i == 6) then [0xd10006c0+len] else []) ++
  (if k = 5 then [0xb202e7e8,0xf29999a8] else [0xb201f3e8,0xf2955568]) ++
  [0x9bc87c08+len*32,if k = 3 then 0xd341fd08 else 0xd342fd08] ++
  (if k = 6 then [0x528000c9,0x9b098108+len*1024]
   else [if k = 3 then 0x8b080508 else 0x8b080908,0xcb080008+len*32]) ++
  [0x91000500+tail,cmp,0x9a8807e8,0xf100001f+(k-1)*1024+len*32,0x54000003,0xd2800000+idx] ++
  (if k = 3 then [0xcb0802cb,0x9100400c+src*32]
   else [0x9100000b+src*32+(if k = 6 then 24 else 16)*1024,0xcb16010c]) ++
  [loopToken t] ++ (if k = 3 then [] else [0xcb0a03ea]) ++
  [cmp,0x54000000,0x8b000c09+idx*65536+src*32,loopToken (t+1)]

def passCode (i : Nat) : List Nat :=
  (if i = 0 then [0x52800020,0x52880001,callocToken,0xb4000000,0xaa0003f5]
   else if i = 6 then [0xd37df119,0x91002321,0x52800020,callocToken,0xb4000000,0xaa0003f5]
   else if i < 6 then [0xaa1503e0,0x52880001,clearToken]
   else [0x91002321,0xaa1503e0,clearToken]) ++
  scheduleCode i false ++
  (if i < 6 then [0xd2800008,0xd2800009] else [0xd2800008,0xd280000a,0x91002329]) ++
  [loopToken (4+i*5)] ++ scheduleCode i true

def suffixCode := [0xaa1503e0,freeToken,0xaa1403e0] ++ restores ++ [tailFreeToken,0xd4200020]

def expectedShell := prefixCode ++ (List.range 8).flatMap passCode ++ suffixCode
/-- Physical transfer to a recovered label or a dynamic linker stub. -/
abbrev Edge := Nat × Nat × Nat × Trace

def arrives (pc dest : Nat) : Trace → Bool
  | [] => pc == dest
  | (addr,w)::rest =>
    addr == pc && pc % 4 == 0 && pc < M &&
    (if w == 0xd503201f then arrives (pc+4) dest rest
     else if w / 2^26 == 5 then arrives (branchTarget pc (w % 2^26) 26) dest rest
     else false)

def edgeOK (e : Edge) : Bool :=
  let (pc,w,dest,path) := e
  pc < M && pc%4 == 0 && dest < M && dest%4 == 0 && w < 2^32 &&
    (if w / 2^26 == 37 || w / 2^26 == 5 then
       arrives (branchTarget pc (w % 2^26) 26) dest path
     else if w / 2^24 == 0x54 || w / 2^24 == 0xb4 then
       arrives (branchTarget pc (w / 32 % 2^19) 19) dest path
     else false)
end A64.Data
