/* Self-contained ARM7TDMI implementations of the demo interfaces.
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

.global __udivsi3
.thumb_func
__udivsi3:
    cmp  r1, #0
    beq  .Ludiv_zero
    movs r2, #0
    movs r3, #32
.Ludiv_bit:
    lsls r0, r0, #1
    adcs r2, r2
    bcs  .Ludiv_subtract
    cmp  r2, r1
    blo  .Ludiv_next
.Ludiv_subtract:
    subs r2, r2, r1
    adds r0, #1
.Ludiv_next:
    subs r3, #1
    bne  .Ludiv_bit
    movs r1, r2
    bx   lr
.Ludiv_zero:
    push {lr}
    bl   .Ldiv0
    movs r0, #0
    movs r1, #0
    pop  {r2}
    bx   r2
.size __udivsi3, .-__udivsi3
.Ldiv0:
    bx   lr

.global __divsi3
.thumb_func
__divsi3:
    movs r2, #0
    b    .Lsigned
.size __divsi3, .-__divsi3
.global __modsi3
.thumb_func
__modsi3:
    movs r2, #1
.Lsigned:
    push {r4, r5, lr}
    movs r5, r2
    movs r4, r0
    cmp  r5, #0
    bne  .Lsigned_abs
    eors r4, r1
.Lsigned_abs:
    cmp  r0, #0
    bge  .Lsigned_rhs
    rsbs r0, r0, #0
.Lsigned_rhs:
    cmp  r1, #0
    bge  .Lsigned_compute
    rsbs r1, r1, #0
.Lsigned_compute:
    bl   __udivsi3
    cmp  r5, #0
    beq  .Lsigned_adjust
    movs r0, r1
.Lsigned_adjust:
    cmp  r4, #0
    bge  .Lsigned_done
    rsbs r0, r0, #0
.Lsigned_done:
    pop  {r4, r5}
    pop  {r2}
    bx   r2
.size __modsi3, .-__modsi3

.global SanitizeItemId
.thumb_func
SanitizeItemId:
    push {lr}
    lsls r0, r0, #16
    lsrs r0, r0, #16
    movs r1, #188
    lsls r1, r1, #1
    cmp  r0, r1
    bls  .Lvalid_item
    movs r0, #0
.Lvalid_item:
    pop  {r1}
    bx   r1
.size SanitizeItemId, .-SanitizeItemId

.global GetItemHoldEffect
.thumb_func
GetItemHoldEffect:
    push {r4, lr}
    ldr  r4, .Litems
    bl   SanitizeItemId
    movs r1, #44
    muls r0, r1
    adds r0, r4, r0
    ldrb r0, [r0, #18]
    pop  {r4}
    pop  {r1}
    bx   r1
    .balign 4
.Litems:
    .word gItems
.size GetItemHoldEffect, .-GetItemHoldEffect

.global gItems
.type gItems, %object
gItems:
    .set .Litem_id, 0
    .rept 377
        .space 18
        .byte (.Litem_id * 197 + 19) & 255
        .space 25
        .set .Litem_id, .Litem_id + 1
    .endr
.size gItems, .-gItems

.bss
.balign 4
.global gSaveBlock1Ptr
.type gSaveBlock1Ptr, %object
gSaveBlock1Ptr:
    .space 4
.size gSaveBlock1Ptr, .-gSaveBlock1Ptr
