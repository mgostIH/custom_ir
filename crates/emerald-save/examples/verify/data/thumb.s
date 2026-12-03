/* Self-contained ARM7TDMI implementations of the four demo interfaces.
 * From this directory, regenerate the embedded executable with GNU binutils:
 *   arm-none-eabi-as -mcpu=arm7tdmi -o /tmp/verify-thumb.o thumb.s
 *   arm-none-eabi-ld -n -Ttext=0x08000100 --section-start=.bss=0x03000040 \
 *     -e GetCameraCoords /tmp/verify-thumb.o -o thumb.elf
 *   arm-none-eabi-readelf -r thumb.elf  # no remaining relocations
 */
.syntax unified
.thumb
.text
.balign 4

.global GetCameraCoords
.thumb_func
GetCameraCoords:
    ldr  r3, .Lget_pointer
    ldr  r3, [r3]
    ldrh r2, [r3]
    strh r2, [r0]
    ldrh r2, [r3, #2]
    strh r2, [r1]
    bx   lr
    .balign 4
.Lget_pointer:
    .word gSaveBlock1Ptr
.size GetCameraCoords, .-GetCameraCoords

.global SetCameraCoords
.thumb_func
SetCameraCoords:
    ldr  r2, .Lset_pointer
    ldr  r2, [r2]
    strh r0, [r2]
    strh r1, [r2, #2]
    bx   lr
    .balign 4
.Lset_pointer:
    .word gSaveBlock1Ptr
.size SetCameraCoords, .-SetCameraCoords

.global CalculateChecksum
.thumb_func
CalculateChecksum:
    push {r4, lr}
    movs r4, r0
    lsls r1, r1, #16
    lsrs r1, r1, #18
    movs r2, #0
    cmp  r1, #0
    beq  .Lfold
.Lsum:
    ldmia r4!, {r0}
    adds r2, r2, r0
    subs r1, r1, #1
    bne  .Lsum
.Lfold:
    lsrs r0, r2, #16
    adds r0, r0, r2
    lsls r0, r0, #16
    lsrs r0, r0, #16
    pop  {r4}
    pop  {r1}
    bx   r1
.size CalculateChecksum, .-CalculateChecksum

.global GetBackgroundEventAtPosition
.thumb_func
GetBackgroundEventAtPosition:
    push {r4, r5, r6, r7, lr}
    lsls r1, r1, #16
    lsrs r5, r1, #16
    lsls r2, r2, #16
    lsrs r6, r2, #16
    lsls r3, r3, #24
    lsrs r7, r3, #24
    ldr  r0, [r0, #4]
    ldr  r4, [r0, #16]
    ldrb r2, [r0, #3]
    cmp  r2, #0
    beq  .Lmiss
.Lrow:
    ldrh r0, [r4]
    cmp  r0, r5
    bne  .Lnext
    ldrh r0, [r4, #2]
    cmp  r0, r6
    bne  .Lnext
    ldrb r0, [r4, #4]
    cmp  r0, #0
    beq  .Lhit
    cmp  r0, r7
    beq  .Lhit
.Lnext:
    adds r4, r4, #12
    subs r2, r2, #1
    bne  .Lrow
.Lmiss:
    movs r0, #0
    b    .Lreturn
.Lhit:
    movs r0, r4
.Lreturn:
    pop  {r4, r5, r6, r7}
    pop  {r1}
    bx   r1
.size GetBackgroundEventAtPosition, .-GetBackgroundEventAtPosition

.bss
.balign 4
.global gSaveBlock1Ptr
.type gSaveBlock1Ptr, %object
gSaveBlock1Ptr:
    .space 4
.size gSaveBlock1Ptr, .-gSaveBlock1Ptr
