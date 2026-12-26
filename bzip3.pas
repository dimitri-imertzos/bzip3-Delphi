unit bzip3;

interface

uses
  System.SysUtils, System.Classes, System.Math,utils,
  System.Threading, System.SyncObjs, libc;

// ---------------------------------------------------------------------------
//  BZ3 error constants
// ---------------------------------------------------------------------------

const
  BZ3_OK                      =  0;
  BZ3_ERR_OUT_OF_BOUNDS       = -1;
  BZ3_ERR_BWT                 = -2;
  BZ3_ERR_CRC                 = -3;
  BZ3_ERR_MALFORMED_HEADER    = -4;
  BZ3_ERR_TRUNCATED_DATA      = -5;
  BZ3_ERR_DATA_TOO_BIG        = -6;
  BZ3_ERR_INIT                = -7;
  BZ3_ERR_DATA_SIZE_TOO_SMALL = -8;

// ---------------------------------------------------------------------------
//  Types
// ---------------------------------------------------------------------------

type
  TByteArray = array of Byte;
  Pbz3_state = Pointer;

// ---------------------------------------------------------------------------
//  Raw libbz3 bindings
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
//  Raw libbz3 bindings
// ---------------------------------------------------------------------------

{$IFDEF WIN32}
function  _bz3_version: PAnsiChar; cdecl; external;
function  _bz3_bound(input_size: NativeUInt): NativeUInt; cdecl; external;
function  _bz3_new(block_size: Integer): Pbz3_state; cdecl; external;
procedure _bz3_free(state: Pbz3_state); cdecl; external;
function  _bz3_last_error(state: Pbz3_state): ShortInt; cdecl; external;
function  _bz3_strerror(state: Pbz3_state): PAnsiChar; cdecl; external;
function  _bz3_encode_block(state: Pbz3_state; buffer: PByte; data_size: Integer): Integer; cdecl; external;
function  _bz3_decode_block(state: Pbz3_state; buffer: PByte; buffer_size: NativeUInt; compressed_size: Integer; orig_size: Integer): Integer; cdecl; external;
function  _bz3_min_memory_needed(block_size: Integer): NativeUInt; cdecl; external;
function  _bz3_orig_size_sufficient_for_decode(block: PByte; block_size: NativeUInt; orig_size: Integer): Integer; cdecl; external;
{$ELSE}
function  bz3_version: PAnsiChar; cdecl; external;
function  bz3_bound(input_size: NativeUInt): NativeUInt; cdecl; external;
function  bz3_new(block_size: Integer): Pbz3_state; cdecl; external;
procedure bz3_free(state: Pbz3_state); cdecl; external;
function  bz3_last_error(state: Pbz3_state): ShortInt; cdecl; external;
function  bz3_strerror(state: Pbz3_state): PAnsiChar; cdecl; external;
function  bz3_encode_block(state: Pbz3_state; buffer: PByte; data_size: Integer): Integer; cdecl; external;
function  bz3_decode_block(state: Pbz3_state; buffer: PByte; buffer_size: NativeUInt; compressed_size: Integer; orig_size: Integer): Integer; cdecl; external;
function  bz3_min_memory_needed(block_size: Integer): NativeUInt; cdecl; external;
function  bz3_orig_size_sufficient_for_decode(block: PByte; block_size: NativeUInt; orig_size: Integer): Integer; cdecl; external;
{$ENDIF}

// ---------------------------------------------------------------------------
//  Exception
// ---------------------------------------------------------------------------

type
  EBZip3Error = class(Exception)
  private
    FCode: Integer;
  public
    constructor Create(const AMsg: string; ACode: Integer);
    property Code: Integer read FCode;
  end;

// ---------------------------------------------------------------------------
//  TBZip3CompressStream  (write-only)
// ---------------------------------------------------------------------------

  TBZip3CompressStream = class(TStream)
  private const
    DEFAULT_BLOCK = 128 * 1024 * 1024;
  private
    FOutput        : TStream;
    FBlockSize     : Cardinal;
    FState         : Pbz3_state;
    FBuffer        : TMemoryStream;
    FWorkBuf       : TByteArray;
    FInSize        : Int64;
    FOutSize       : Int64;
    FHeaderWritten : Boolean;
    FFinalized     : Boolean;
    FNumBlocks     : Cardinal;
    FNumBlocksPos  : Int64;

    procedure WriteHeader;
    procedure FlushBlock;
    procedure CheckBZ3(ACode: ShortInt; const AContext: string);
  public
    constructor Create(AOutput: TStream; ABlockSize: Cardinal = DEFAULT_BLOCK);
    destructor  Destroy; override;

    function Write(const Buffer; Count: LongInt): LongInt; override;
    function Read(var Buffer; Count: LongInt): LongInt; override;

    procedure Finalize;

    property InSize    : Int64    read FInSize;
    property OutSize   : Int64    read FOutSize;
    property BlockSize : Cardinal read FBlockSize;
  end;

// ---------------------------------------------------------------------------
//  TBZip3DecompressStream  (read-only, single-threaded)
// ---------------------------------------------------------------------------

  TBZip3DecompressStream = class(TStream)
  private
    FInput       : TStream;
    FBlockSize   : Cardinal;
    FState       : Pbz3_state;
    FOutBuf      : TMemoryStream;
    FWorkBuf     : TByteArray;
    FInSize      : Int64;
    FOutSize     : Int64;
    FHeaderRead  : Boolean;
    FEndOfStream : Boolean;
    FNumBlocks   : Cardinal;
    FBlocksRead  : Cardinal;

    procedure ReadHeader;
    function  ReadBlock: Boolean;
    function  SafeRead(var Buf; Size: Integer): Integer;
  public
    constructor Create(AInput: TStream);
    destructor  Destroy; override;

    function Read(var Buffer; Count: LongInt): LongInt; override;

    property InSize      : Int64   read FInSize;
    property OutSize     : Int64   read FOutSize;
    property EndOfStream : Boolean read FEndOfStream;
  end;

// ---------------------------------------------------------------------------
//  TBZip3MTDecompressStream  (read-only, multi-threaded)
// ---------------------------------------------------------------------------

  TBZip3BlockSlot = record
    CompData : TByteArray;
    State    : Pbz3_state;
    CompSize : Integer;
    OrigSize : Integer;
    Task     : ITask;
    Error    : string;
  end;

  TBZip3MTDecompressStream = class(TStream)
  private
    FInput        : TStream;
    FBlockSize    : Cardinal;
    FThreadCount  : Integer;
    FInSize       : Int64;
    FOutSize      : Int64;
    FHeaderRead   : Boolean;
    FEndOfStream  : Boolean;
    FNumBlocks    : Cardinal;
    FBlocksRead   : Cardinal;

    FSlots        : array of TBZip3BlockSlot;
    FReadHead     : Integer;
    FServeHead    : Integer;
    FActiveSlots  : Integer;
    FServePos     : Integer;

    procedure ReadHeader;
    function  SafeRead(var Buf; Size: Integer): Integer;
    function  FillSlot(SlotIdx: Integer): Boolean;
    function  AdvanceServeHead: Boolean;
    procedure PrimePipeline;
  public
    constructor Create(AInput: TStream; AThreadCount: Integer = 0);
    destructor  Destroy; override;

    function Read(var Buffer; Count: LongInt): LongInt; override;

    property InSize      : Int64   read FInSize;
    property OutSize     : Int64   read FOutSize;
    property ThreadCount : Integer read FThreadCount;
    property EndOfStream : Boolean read FEndOfStream;
  end;

// ---------------------------------------------------------------------------
//  One-shot helpers
// ---------------------------------------------------------------------------

function BZip3Compress(Input, Output: TStream; BlockSize: Cardinal = 128 * 1024 * 1024): Boolean;
function BZip3Decompress(Input, Output: TStream): Boolean;
function BZip3DecompressMT(Input, Output: TStream; ThreadCount: Integer = 0): Boolean;

// ---------------------------------------------------------------------------
//  Utility
// ---------------------------------------------------------------------------

function BZip3Version: string;
function BZip3Bound(AInputSize: NativeUInt): NativeUInt;
function BZip3MinMemory(ABlockSize: Integer): NativeUInt;

procedure __chkstk_noalloc; cdecl;

implementation

procedure __chkstk_noalloc; assembler;
asm
  ret
end;




{$IFDEF WIN32}
{$LINK 'libbz3.obj'}
{$ELSE}
{$LINK 'libbz3.o'}
{$ENDIF}

// ===========================================================================
//  EBZip3Error
// ===========================================================================

constructor EBZip3Error.Create(const AMsg: string; ACode: Integer);
begin
  inherited Create(AMsg);
  FCode := ACode;
end;

// ===========================================================================
//  Internal helpers
// ===========================================================================

procedure WriteLE32(AStream: TStream; AValue: Cardinal);
begin
  AStream.WriteBuffer(AValue, SizeOf(AValue));
end;

function ReadLE32(AStream: TStream): Cardinal;
begin
  AStream.ReadBuffer(Result, SizeOf(Result));
end;

// ===========================================================================
//  TBZip3CompressStream
// ===========================================================================

constructor TBZip3CompressStream.Create(AOutput: TStream; ABlockSize: Cardinal);
const
  MIN_BLOCK = 65 * 1024;
  MAX_BLOCK = 511 * 1024 * 1024;
begin
  inherited Create;
  FOutput    := AOutput;
  FBlockSize := ABlockSize;
  if FBlockSize < MIN_BLOCK then FBlockSize := MIN_BLOCK;
  if FBlockSize > MAX_BLOCK then FBlockSize := MAX_BLOCK;



    {$IFDEF WIN32}
  FState := _bz3_new(FBlockSize);
  {$ELSE}
  FState := bz3_new(FBlockSize);
  {$ENDIF}

  if FState = nil then
    raise EBZip3Error.Create(
      '[BZip3] bz3_new failed — out of memory or invalid block size',
      BZ3_ERR_INIT);



      {$IFDEF WIN32}
  SetLength(FWorkBuf, _bz3_bound(FBlockSize));
  {$ELSE}
   SetLength(FWorkBuf, bz3_bound(FBlockSize));
  {$ENDIF}
  FBuffer        := TMemoryStream.Create;
  FInSize        := 0;
  FOutSize       := 0;
  FNumBlocks     := 0;
  FNumBlocksPos  := 0;
  FHeaderWritten := False;
  FFinalized     := False;
end;

destructor TBZip3CompressStream.Destroy;
begin
  try
    if not FFinalized then Finalize;
  except
  end;
  FBuffer.Free;

        {$IFDEF WIN32}
 if FState <> nil then _bz3_free(FState);
  {$ELSE}
    if FState <> nil then bz3_free(FState);
  {$ENDIF}
  inherited Destroy;
end;

        {$IFDEF WIN32}
procedure TBZip3CompressStream.CheckBZ3(ACode: ShortInt; const AContext: string);
begin
  if ACode <> BZ3_OK then
    raise EBZip3Error.CreateFmt('[BZip3] %s: %s (error %d)',
      [AContext, string(AnsiString(_bz3_strerror(FState))), ACode]);
end;
  {$ELSE}
procedure TBZip3CompressStream.CheckBZ3(ACode: ShortInt; const AContext: string);
begin
  if ACode <> BZ3_OK then
    raise EBZip3Error.CreateFmt('[BZip3] %s: %s (error %d)',
      [AContext, string(AnsiString(bz3_strerror(FState))), ACode]);
end;
  {$ENDIF}


   {
procedure TBZip3CompressStream.WriteHeader;
begin
  if FHeaderWritten then Exit;
  FHeaderWritten := True;

  FOutput.WriteBuffer(AnsiString('BZ3v1')[1], 5);
  WriteLE32(FOutput, FBlockSize);
  FNumBlocksPos := FOutput.Position;
  WriteLE32(FOutput, 0);

  Inc(FOutSize, 13);
end;     }
procedure TBZip3CompressStream.WriteHeader;
begin
  if FHeaderWritten then Exit;
  FHeaderWritten := True;

  FOutput.WriteBuffer(AnsiString('BZ3v1')[1], 5);
  WriteLE32(FOutput, FBlockSize);
  // Remove: WriteLE32(FOutput, 0);
  // Remove: FNumBlocksPos tracking

  Inc(FOutSize, 9); // Was 13, now just 5+4=9
end;

procedure TBZip3CompressStream.Finalize;
begin
  if FFinalized then Exit;
  FFinalized := True;
  if not FHeaderWritten then WriteHeader;
  FlushBlock;
  // Remove the seek-back code entirely
end;

procedure TBZip3CompressStream.FlushBlock;
var
  n        : Integer;
  CompSize : Integer;
begin
  n := FBuffer.Size;
  if n = 0 then Exit;

  FBuffer.Position := 0;

  {$IFDEF WIN32}
  if Length(FWorkBuf) < Integer(_bz3_bound(n)) then
    SetLength(FWorkBuf, _bz3_bound(n));
  {$ELSE}
  if Length(FWorkBuf) < Integer(bz3_bound(n)) then
    SetLength(FWorkBuf, bz3_bound(n));
  {$ENDIF}

  Move(FBuffer.Memory^, FWorkBuf[0], n);

  {$IFDEF WIN32}
  CompSize := _bz3_encode_block(FState, @FWorkBuf[0], n);
  if CompSize < 0 then
    CheckBZ3(_bz3_last_error(FState), 'bz3_encode_block');
  {$ELSE}
  CompSize := bz3_encode_block(FState, @FWorkBuf[0], n);
  if CompSize < 0 then
    CheckBZ3(bz3_last_error(FState), 'bz3_encode_block');
  {$ENDIF}

  FOutput.WriteBuffer(CompSize, SizeOf(CompSize));
  FOutput.WriteBuffer(n,        SizeOf(n));
  FOutput.WriteBuffer(FWorkBuf[0], CompSize);

  Inc(FOutSize, SizeOf(CompSize) + SizeOf(n) + CompSize);
  Inc(FInSize, n);
  Inc(FNumBlocks);

  FBuffer.Clear;
end;

function TBZip3CompressStream.Write(const Buffer; Count: LongInt): LongInt;
var
  Src      : PByte;
  Processed: Integer;
  CanWrite : Integer;
begin
  if FFinalized then
    raise EBZip3Error.Create('[BZip3] Write after Finalize', BZ3_ERR_DATA_TOO_BIG);
  if not FHeaderWritten then WriteHeader;

  Result    := Count;
  Src       := @Buffer;
  Processed := 0;

  while Processed < Count do
  begin
    CanWrite := Min(Integer(FBlockSize) - Integer(FBuffer.Size),
                   Count - Processed);
    FBuffer.Write(Src[Processed], CanWrite);
    Inc(Processed, CanWrite);
    if Integer(FBuffer.Size) >= Integer(FBlockSize) then
      FlushBlock;
  end;
end;

function TBZip3CompressStream.Read(var Buffer; Count: LongInt): LongInt;
begin
  raise EBZip3Error.Create(
    '[BZip3] Read not supported on TBZip3CompressStream',
    BZ3_ERR_OUT_OF_BOUNDS);
end;
  {
procedure TBZip3CompressStream.Finalize;
var
  SavePos: Int64;
begin
  if FFinalized then Exit;
  FFinalized := True;
  if not FHeaderWritten then WriteHeader;
  FlushBlock;

  SavePos := FOutput.Position;
  FOutput.Position := FNumBlocksPos;
  WriteLE32(FOutput, FNumBlocks);
  FOutput.Position := SavePos;
end;       }

// ===========================================================================
//  TBZip3DecompressStream  (single-threaded)
// ===========================================================================

constructor TBZip3DecompressStream.Create(AInput: TStream);
begin
  inherited Create;
  FInput       := AInput;
  FOutBuf      := TMemoryStream.Create;
  FState       := nil;
  FBlockSize   := 0;
  FInSize      := 0;
  FOutSize     := 0;
  FHeaderRead  := False;
  FEndOfStream := False;
  FNumBlocks   := 0;
  FBlocksRead  := 0;
end;

destructor TBZip3DecompressStream.Destroy;
begin
  FOutBuf.Free;
  {$IFDEF WIN32}
  if FState <> nil then _bz3_free(FState);
     {$ELSE}
    if FState <> nil then bz3_free(FState);
          {$ENDIF}
  inherited Destroy;
end;

function TBZip3DecompressStream.SafeRead(var Buf; Size: Integer): Integer;
var
  Total, Got: Integer;
  P         : PByte;
begin
  Total := 0; P := @Buf;
  while Total < Size do
  begin
    Got := FInput.Read(P[Total], Size - Total);
    if Got <= 0 then Break;
    Inc(Total, Got);
  end;
  Result := Total;
end;

procedure TBZip3DecompressStream.ReadHeader;
var
  Magic: array[0..4] of AnsiChar;
  Got  : Integer;
begin
  if FHeaderRead then Exit;
  FHeaderRead := True;

  Got := SafeRead(Magic[0], 5);
  if Got <> 5 then
    raise EBZip3Error.Create(
      '[BZip3] Missing or truncated stream header',
      BZ3_ERR_MALFORMED_HEADER);
  Inc(FInSize, 5);

  if (Magic[0] <> 'B') or (Magic[1] <> 'Z') or (Magic[2] <> '3') or
     (Magic[3] <> 'v') or (Magic[4] <> '1') then
    raise EBZip3Error.Create(
      '[BZip3] Bad magic bytes — not a BZ3 stream',
      BZ3_ERR_MALFORMED_HEADER);

  FBlockSize := ReadLE32(FInput);
  Inc(FInSize, 4);

  // Block count no longer in header - read until EOF
  FNumBlocks := MaxInt;

  {$IFDEF WIN32}
  FState := _bz3_new(FBlockSize);
  if FState = nil then
    raise EBZip3Error.Create(
      '[BZip3] bz3_new failed during decompress init',
      BZ3_ERR_INIT);
  SetLength(FWorkBuf, _bz3_bound(FBlockSize));
  {$ELSE}
  FState := bz3_new(FBlockSize);
  if FState = nil then
    raise EBZip3Error.Create(
      '[BZip3] bz3_new failed during decompress init',
      BZ3_ERR_INIT);
  SetLength(FWorkBuf, bz3_bound(FBlockSize));
  {$ENDIF}
end;

function TBZip3DecompressStream.ReadBlock: Boolean;
var
  CompSize : Integer;
  OrigSize : Integer;
  Got      : Integer;
  DecompSz : Integer;
begin
  Result := False;

  if FEndOfStream then
    Exit;

  Got := SafeRead(CompSize, SizeOf(CompSize));
  if Got <> SizeOf(CompSize) then
  begin
    FEndOfStream := True;
    Exit;
  end;
  Inc(FInSize, Got);

  Got := SafeRead(OrigSize, SizeOf(OrigSize));
  if Got <> SizeOf(OrigSize) then
  begin
    FEndOfStream := True;
    Exit;
  end;
  Inc(FInSize, Got);

  if (CompSize <= 0) or (OrigSize <= 0) then
  begin
    FEndOfStream := True;
    Exit;
  end;

  if Length(FWorkBuf) < CompSize then
    SetLength(FWorkBuf, CompSize);

  Got := SafeRead(FWorkBuf[0], CompSize);
  if Got <> CompSize then
  begin
    FEndOfStream := True;
    raise EBZip3Error.Create('[BZip3] Truncated block data', BZ3_ERR_TRUNCATED_DATA);
  end;
  Inc(FInSize, Got);

  {$IFDEF WIN32}
  DecompSz := _bz3_decode_block(FState, @FWorkBuf[0], Length(FWorkBuf),
                               CompSize, OrigSize);
  if DecompSz < 0 then
    raise EBZip3Error.CreateFmt(
      '[BZip3] bz3_decode_block failed: %s (error %d)',
      [string(AnsiString(_bz3_strerror(FState))), _bz3_last_error(FState)]);
  {$ELSE}
  DecompSz := bz3_decode_block(FState, @FWorkBuf[0], Length(FWorkBuf),
                               CompSize, OrigSize);
  if DecompSz < 0 then
    raise EBZip3Error.CreateFmt(
      '[BZip3] bz3_decode_block failed: %s (error %d)',
      [string(AnsiString(bz3_strerror(FState))), bz3_last_error(FState)]);
  {$ENDIF}

  FOutBuf.Clear;
  FOutBuf.WriteBuffer(FWorkBuf[0], DecompSz);
  FOutBuf.Position := 0;
  Inc(FOutSize, DecompSz);
  Inc(FBlocksRead);

  Result := True;
end;

function TBZip3DecompressStream.Read(var Buffer; Count: LongInt): LongInt;
var
  Dst     : PByte;
  CopyNow : Integer;
begin
  if not FHeaderRead then ReadHeader;
  Result := 0;
  Dst    := @Buffer;

  while Result < Count do
  begin
    CopyNow := Min(Count - Result,
                   Integer(FOutBuf.Size - FOutBuf.Position));
    if CopyNow > 0 then
    begin
      FOutBuf.Read(Dst[Result], CopyNow);
      Inc(Result, CopyNow);
    end
    else
    begin
      if FEndOfStream then Break;
      if not ReadBlock then Break;
    end;
  end;
end;

// ===========================================================================
//  TBZip3MTDecompressStream  (multi-threaded)
// ===========================================================================

constructor TBZip3MTDecompressStream.Create(AInput: TStream; AThreadCount: Integer);
var
  i: Integer;
begin
  inherited Create;
  FInput       := AInput;
  FInSize      := 0;
  FOutSize     := 0;
  FHeaderRead  := False;
  FEndOfStream := False;
  FNumBlocks   := 0;
  FBlocksRead  := 0;
  FReadHead    := 0;
  FServeHead   := 0;
  FActiveSlots := 0;
  FServePos    := 0;

  if AThreadCount <= 0 then
    FThreadCount := TThread.ProcessorCount
  else
    FThreadCount := AThreadCount;

  SetLength(FSlots, FThreadCount);
  for i := 0 to FThreadCount - 1 do
    FSlots[i].State := nil;
end;

destructor TBZip3MTDecompressStream.Destroy;
var
  i: Integer;
begin
  for i := 0 to FThreadCount - 1 do
  begin
    if Assigned(FSlots[i].Task) then
    begin
      try FSlots[i].Task.Wait; except end;
      FSlots[i].Task := nil;
    end;
    if FSlots[i].State <> nil then
    begin
      {$IFDEF WIN32}
      _bz3_free(FSlots[i].State);
      {$ELSE}
      bz3_free(FSlots[i].State);
      {$ENDIF}
      FSlots[i].State := nil;
    end;
  end;
  inherited Destroy;
end;

function TBZip3MTDecompressStream.SafeRead(var Buf; Size: Integer): Integer;
var
  Total, Got: Integer;
  P         : PByte;
begin
  Total := 0; P := @Buf;
  while Total < Size do
  begin
    Got := FInput.Read(P[Total], Size - Total);
    if Got <= 0 then Break;
    Inc(Total, Got);
  end;
  Result := Total;
end;

procedure TBZip3MTDecompressStream.ReadHeader;
var
  Magic: array[0..4] of AnsiChar;
  Got  : Integer;
  i    : Integer;
begin
  if FHeaderRead then Exit;
  FHeaderRead := True;

  Got := SafeRead(Magic[0], 5);
  if Got <> 5 then
    raise EBZip3Error.Create(
      '[BZip3] Missing or truncated stream header',
      BZ3_ERR_MALFORMED_HEADER);
  Inc(FInSize, 5);

  if (Magic[0] <> 'B') or (Magic[1] <> 'Z') or (Magic[2] <> '3') or
     (Magic[3] <> 'v') or (Magic[4] <> '1') then
    raise EBZip3Error.Create(
      '[BZip3] Bad magic bytes — not a BZ3 stream',
      BZ3_ERR_MALFORMED_HEADER);

  FBlockSize := ReadLE32(FInput);
  Inc(FInSize, 4);

  // Block count no longer in header - read until EOF
  FNumBlocks := MaxInt;

  for i := 0 to FThreadCount - 1 do
  begin
    {$IFDEF WIN32}
    FSlots[i].State := _bz3_new(FBlockSize);
    if FSlots[i].State = nil then
      raise EBZip3Error.Create('[BZip3] bz3_new failed for MT slot', BZ3_ERR_INIT);
    SetLength(FSlots[i].CompData, _bz3_bound(FBlockSize));
    {$ELSE}
    FSlots[i].State := bz3_new(FBlockSize);
    if FSlots[i].State = nil then
      raise EBZip3Error.Create('[BZip3] bz3_new failed for MT slot', BZ3_ERR_INIT);
    SetLength(FSlots[i].CompData, bz3_bound(FBlockSize));
    {$ENDIF}
  end;
end;

function TBZip3MTDecompressStream.FillSlot(SlotIdx: Integer): Boolean;
var
  Slot    : ^TBZip3BlockSlot;
  CompSize: Integer;
  OrigSize: Integer;
  Got     : Integer;
begin
  Result := False;

  if FEndOfStream then
    Exit;

  Slot           := @FSlots[SlotIdx];
  Slot^.Task     := nil;
  Slot^.Error    := '';
  Slot^.CompSize := 0;
  Slot^.OrigSize := 0;

  Got := SafeRead(CompSize, SizeOf(CompSize));
  if Got <> SizeOf(CompSize) then
  begin
    FEndOfStream := True;
    Exit;
  end;
  Inc(FInSize, Got);

  Got := SafeRead(OrigSize, SizeOf(OrigSize));
  if Got <> SizeOf(OrigSize) then
  begin
    FEndOfStream := True;
    Exit;
  end;
  Inc(FInSize, Got);

  if (CompSize <= 0) or (OrigSize <= 0) then
  begin
    FEndOfStream := True;
    Exit;
  end;

  if Length(Slot^.CompData) < CompSize then
    SetLength(Slot^.CompData, CompSize);

  Got := SafeRead(Slot^.CompData[0], CompSize);
  if Got <> CompSize then
  begin
    FEndOfStream := True;
    raise EBZip3Error.Create('[BZip3] Truncated block data (MT)', BZ3_ERR_TRUNCATED_DATA);
  end;
  Inc(FInSize, Got);

  Slot^.CompSize := CompSize;
  Slot^.OrigSize := OrigSize;
  Inc(FBlocksRead);

  Slot^.Task := TTask.Run(
    procedure
    var
      S       : ^TBZip3BlockSlot;
      DecompSz: Integer;
    begin
      S := @FSlots[SlotIdx];
      try
        {$IFDEF WIN32}
        DecompSz := _bz3_decode_block(
          S^.State,
          @S^.CompData[0],
          Length(S^.CompData),
          S^.CompSize,
          S^.OrigSize);
        if DecompSz < 0 then
          raise EBZip3Error.CreateFmt(
            '[BZip3] bz3_decode_block failed in worker (error %d)',
            [_bz3_last_error(S^.State)]);
        {$ELSE}
        DecompSz := bz3_decode_block(
          S^.State,
          @S^.CompData[0],
          Length(S^.CompData),
          S^.CompSize,
          S^.OrigSize);
        if DecompSz < 0 then
          raise EBZip3Error.CreateFmt(
            '[BZip3] bz3_decode_block failed in worker (error %d)',
            [bz3_last_error(S^.State)]);
        {$ENDIF}
        S^.OrigSize := DecompSz;
      except
        on E: Exception do
          S^.Error := E.Message;
      end;
    end);

  Result := True;
end;

procedure TBZip3MTDecompressStream.PrimePipeline;
begin
  while (FActiveSlots < FThreadCount) and not FEndOfStream do
  begin
    if FillSlot(FReadHead) then
    begin
      FReadHead    := (FReadHead + 1) mod FThreadCount;
      Inc(FActiveSlots);
    end
    else
    begin
      FEndOfStream := True;
      Break;
    end;
  end;
end;

function TBZip3MTDecompressStream.AdvanceServeHead: Boolean;
var
  Slot: ^TBZip3BlockSlot;
begin
  Result := False;
  if FActiveSlots = 0 then Exit;

  Slot := @FSlots[FServeHead];

  if Assigned(Slot^.Task) then
  begin
    Slot^.Task.Wait;
    Slot^.Task := nil;
  end;

  if Slot^.Error <> '' then
    raise EBZip3Error.Create(Slot^.Error, BZ3_ERR_CRC);

  if Slot^.OrigSize = 0 then
  begin
    Dec(FActiveSlots);
    FServeHead := (FServeHead + 1) mod FThreadCount;
    FServePos  := 0;
    Exit;
  end;

  Result := True;
end;

function TBZip3MTDecompressStream.Read(var Buffer; Count: LongInt): LongInt;
var
  Dst     : PByte;
  CopyNow : Integer;
  Slot    : ^TBZip3BlockSlot;
begin
  if not FHeaderRead then
  begin
    ReadHeader;
    PrimePipeline;
  end;

  Result := 0;
  Dst    := @Buffer;

  while Result < Count do
  begin
    if (FActiveSlots = 0) and FEndOfStream then Break;

    if FActiveSlots < FThreadCount then PrimePipeline;

    if not AdvanceServeHead then Break;

    Slot := @FSlots[FServeHead];

    while (Result < Count) and (FServePos < Slot^.OrigSize) do
    begin
      CopyNow := Min(Count - Result, Slot^.OrigSize - FServePos);
      Move(Slot^.CompData[FServePos], Dst[Result], CopyNow);
      Inc(FServePos, CopyNow);
      Inc(Result,    CopyNow);
      Inc(FOutSize,  CopyNow);
    end;

    if FServePos >= Slot^.OrigSize then
    begin
      Dec(FActiveSlots);
      FServeHead := (FServeHead + 1) mod FThreadCount;
      FServePos  := 0;
    end;
  end;
end;

// ===========================================================================
//  One-shot helpers
// ===========================================================================

function BZip3Compress(Input, Output: TStream; BlockSize: Cardinal): Boolean;
var
  Comp: TBZip3CompressStream;
  Buf : TByteArray;
  Got : Integer;
const
  CHUNK = 256 * 1024;
begin
  Result := False;
  Comp   := TBZip3CompressStream.Create(Output, BlockSize);
  try
    SetLength(Buf, CHUNK);
    repeat
      Got := Input.Read(Buf[0], CHUNK);
      if Got > 0 then Comp.Write(Buf[0], Got);
    until Got = 0;
    Comp.Finalize;
    Result := True;
  finally
    Comp.Free;
  end;
end;

function BZip3Decompress(Input, Output: TStream): Boolean;
var
  Decomp: TBZip3DecompressStream;
  Buf   : TByteArray;
  Got   : Integer;
const
  CHUNK = 256 * 1024;
begin
  Result := False;
  Decomp := TBZip3DecompressStream.Create(Input);
  try
    SetLength(Buf, CHUNK);
    repeat
      Got := Decomp.Read(Buf[0], CHUNK);
      if Got > 0 then Output.WriteBuffer(Buf[0], Got);
    until Got = 0;
    Result := True;
  finally
    Decomp.Free;
  end;
end;

function BZip3DecompressMT(Input, Output: TStream; ThreadCount: Integer): Boolean;
var
  Decomp: TBZip3MTDecompressStream;
  Buf   : TByteArray;
  Got   : Integer;
const
  CHUNK = 256 * 1024;
begin
  Result := False;
  Decomp := TBZip3MTDecompressStream.Create(Input, ThreadCount);
  try
    SetLength(Buf, CHUNK);
    repeat
      Got := Decomp.Read(Buf[0], CHUNK);
      if Got > 0 then Output.WriteBuffer(Buf[0], Got);
    until Got = 0;
    Result := True;
  finally
    Decomp.Free;
  end;
end;

// ===========================================================================
//  Utility
// ===========================================================================

function BZip3Version: string;
begin
  {$IFDEF WIN32}
  Result := string(AnsiString(_bz3_version));
  {$ELSE}
  Result := string(AnsiString(bz3_version));
  {$ENDIF}
end;

function BZip3Bound(AInputSize: NativeUInt): NativeUInt;
begin
  {$IFDEF WIN32}
  Result := _bz3_bound(AInputSize);
  {$ELSE}
  Result := bz3_bound(AInputSize);
  {$ENDIF}
end;

function BZip3MinMemory(ABlockSize: Integer): NativeUInt;
begin
  {$IFDEF WIN32}
  Result := _bz3_min_memory_needed(ABlockSize);
  {$ELSE}
  Result := bz3_min_memory_needed(ABlockSize);
  {$ENDIF}
end;


end.
