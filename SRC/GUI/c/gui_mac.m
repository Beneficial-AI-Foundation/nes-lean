/* What GUI.MacRun needs from macOS and lean-gtk does not offer. Compile with ARC. Linked only into
   leannes-mac: lean-gtk's lgtk_appkit.m has the main thread run AppKit and Lean run on another one, so
   the calls into AppKit here wait for the main thread. */
#import <AppKit/AppKit.h>
#import <QuartzCore/QuartzCore.h>
#include <pthread.h>
#include <lean/lean.h>

/* The height in points that the inside of a titled window can have on the main screen (the one with the
   menu bar, where lean-gtk opens its window), between the menu bar and the Dock. 0 if it is not known. */
LEAN_EXPORT lean_obj_res gui_mac_usable_height(void) {
    __block double height = 0;
    void (^ask)(void) = ^{
        @autoreleasepool {
            NSScreen *screen = NSScreen.screens.firstObject;
            if (screen)
                height = [NSWindow contentRectForFrameRect:screen.visibleFrame
                                                 styleMask:NSWindowStyleMaskTitled].size.height;
        }
    };
    if (pthread_main_np()) ask();
    else dispatch_sync(dispatch_get_main_queue(), ask);
    return lean_io_result_mk_ok(lean_box_uint32(height > 0 && height < 1e6 ? (uint32_t)height : 0));
}

/* Two settings for lean-gtk's window, which it leaves at their defaults.
   The picture is enlarged so that each of its pixels becomes a square of the screen's pixels; the default
   is a smooth enlargement.
   The window has the colour space of the pictures, sRGB. With the default, that of the screen, Core
   Animation converts every picture on the CPU before lgtk_mac_present returns: 1.7 ms instead of 0.5 ms
   for 768 x 720 pixels, 14 ms instead of 2.4 ms for 2048 x 1920. The window as a whole is then converted
   for the screen by macOS.
   The layer is where lgtk_mac_open puts it: the only sublayer of the content view's layer, the view being
   an LGTKSurfaceView. The answer says whether it was found. */
LEAN_EXPORT lean_obj_res gui_mac_picture(void) {
    __block uint8_t found = 0;
    void (^set)(void) = ^{
        @autoreleasepool {
            for (NSWindow *window in NSApp.windows) {
                NSView *view = window.contentView;
                if (![NSStringFromClass(view.class) isEqualToString:@"LGTKSurfaceView"] ||
                    view.layer.sublayers.count != 1) continue;
                view.layer.sublayers.firstObject.magnificationFilter = kCAFilterNearest;
                window.colorSpace = NSColorSpace.sRGBColorSpace;
                found = 1;
            }
        }
    };
    if (pthread_main_np()) set();
    else dispatch_sync(dispatch_get_main_queue(), set);
    return lean_io_result_mk_ok(lean_box(found));
}

/* Tell macOS that a person waits for what this program and the calling thread do. To call again is harmless.
   The thread then wakes from a wait about 0.5 ms late instead of 1 ms (medians).
   The activity, held until the program ends, keeps macOS from slowing the program down when its window is
   not in front: without it the same work took 1.3 to 1.5 times as long over a minute, and frames were
   dropped. It does not keep the computer awake. */
LEAN_EXPORT lean_obj_res gui_mac_interactive(void) {
    static id activity;
    if (!activity)
        activity = [NSProcessInfo.processInfo
            beginActivityWithOptions:NSActivityUserInitiatedAllowingIdleSystemSleep | NSActivityLatencyCritical
                              reason:@"A game is running"];
    (void)pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    return lean_io_result_mk_ok(lean_box(0));
}
