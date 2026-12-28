#import <UIKit/UIKit.h>
#import <objc/runtime.h>
#include "bindings/bindings.h"

@interface SimpleSceneDelegate : UIResponder <UIWindowSceneDelegate>
@property (strong, nonatomic) UIWindow *window;
@end

static __weak SimpleSceneDelegate *gSimpleSceneDelegate = nil;
static __weak UIWindowScene *gSimpleActiveScene = nil;
static UIWindow *gSimpleCapturedWindow = nil;
static IMP gOrigMakeKeyAndVisible = NULL;
static BOOL gSimpleAttaching = NO;

static void SimpleSyncViewHierarchy(UIView *view, CGRect bounds) {
	if (!view) {
		return;
	}
	if (!CGRectEqualToRect(view.frame, bounds)) {
		view.frame = bounds;
	}
	for (UIView *sub in view.subviews) {
		NSString *cls = NSStringFromClass([sub class]);
		NSLog(@"[SimpleSceneDelegate] child class=%@ before=%@ bounds=%@ superBounds=%@",
			cls, NSStringFromCGRect(sub.frame), NSStringFromCGRect(sub.bounds), NSStringFromCGRect(view.bounds));
		if ([cls containsString:@"WebView"] || [cls containsString:@"Tao"] || [cls containsString:@"Wry"]) {
			sub.frame = view.bounds;
			[sub setNeedsLayout];
		}
	}
	[view setNeedsLayout];
}

static void SimpleAttachWindow(UIWindow *win, UIWindowScene *scene, SimpleSceneDelegate *delegate) {
	if (!win || !scene || gSimpleAttaching) {
		return;
	}
	gSimpleAttaching = YES;
	if (win.windowScene != scene) {
		win.windowScene = scene;
	}
	CGRect sceneBounds = scene.coordinateSpace.bounds;
	if (!CGRectEqualToRect(win.frame, sceneBounds)) {
		win.frame = sceneBounds;
	}
	win.hidden = NO;
	if (delegate && delegate.window != win) {
		delegate.window = win;
	}
	if (gOrigMakeKeyAndVisible) {
		((void (*)(id, SEL))gOrigMakeKeyAndVisible)(win, @selector(makeKeyAndVisible));
	}
	if (win.rootViewController && win.rootViewController.view) {
		SimpleSyncViewHierarchy(win.rootViewController.view, win.bounds);
	}
	NSLog(@"[SimpleSceneDelegate] attached window=%@ frame=%@ bounds=%@ scale=%.1f rootVC=%@",
		win, NSStringFromCGRect(win.frame), NSStringFromCGRect(win.bounds),
		(double)win.contentScaleFactor, win.rootViewController);
	gSimpleAttaching = NO;
}

static void SimpleSwizzledMakeKeyAndVisible(id self, SEL _cmd) {
	UIWindow *win = (UIWindow *)self;
	gSimpleCapturedWindow = win;
	UIWindowScene *scene = gSimpleActiveScene;
	if (!scene) {
		for (UIScene *s in [UIApplication sharedApplication].connectedScenes) {
			if ([s isKindOfClass:[UIWindowScene class]]) {
				scene = (UIWindowScene *)s;
				break;
			}
		}
	}
	if (scene) {
		SimpleAttachWindow(win, scene, gSimpleSceneDelegate);
	} else if (gOrigMakeKeyAndVisible) {
		((void (*)(id, SEL))gOrigMakeKeyAndVisible)(self, _cmd);
	}
}

static void SimpleInstallWindowSceneBridge(void) {
	static dispatch_once_t onceToken;
	dispatch_once(&onceToken, ^{
		Method m = class_getInstanceMethod([UIWindow class], @selector(makeKeyAndVisible));
		if (m) {
			gOrigMakeKeyAndVisible = method_setImplementation(m, (IMP)SimpleSwizzledMakeKeyAndVisible);
		}
	});
}

@implementation SimpleSceneDelegate

- (void)scene:(UIScene *)scene
    willConnectToSession:(UISceneSession *)session
    options:(UISceneConnectionOptions *)connectionOptions {
	if (![scene isKindOfClass:[UIWindowScene class]]) {
		return;
	}
	UIWindowScene *windowScene = (UIWindowScene *)scene;
	gSimpleSceneDelegate = self;
	gSimpleActiveScene = windowScene;
	NSLog(@"[SimpleSceneDelegate] willConnectToSession scene=%@ capturedWindow=%@",
		windowScene, gSimpleCapturedWindow);
	if (gSimpleCapturedWindow) {
		SimpleAttachWindow(gSimpleCapturedWindow, windowScene, self);
	}
	dispatch_async(dispatch_get_main_queue(), ^{
		if (gSimpleCapturedWindow) {
			SimpleAttachWindow(gSimpleCapturedWindow, windowScene, self);
		}
	});
	dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(300 * NSEC_PER_MSEC)),
		dispatch_get_main_queue(), ^{
			if (gSimpleCapturedWindow) {
				SimpleAttachWindow(gSimpleCapturedWindow, windowScene, self);
			}
		});
}

- (void)windowScene:(UIWindowScene *)windowScene
    didUpdateCoordinateSpace:(id<UICoordinateSpace>)previousCoordinateSpace
    interfaceOrientation:(UIInterfaceOrientation)previousInterfaceOrientation
    traitCollection:(UITraitCollection *)previousTraitCollection {
	if (gSimpleCapturedWindow && gSimpleCapturedWindow.rootViewController && gSimpleCapturedWindow.rootViewController.view) {
		CGRect bounds = windowScene.coordinateSpace.bounds;
		if (!CGRectEqualToRect(gSimpleCapturedWindow.frame, bounds)) {
			gSimpleCapturedWindow.frame = bounds;
		}
		SimpleSyncViewHierarchy(gSimpleCapturedWindow.rootViewController.view, gSimpleCapturedWindow.bounds);
	}
}

@end

int main(int argc, char * argv[]) {
	SimpleInstallWindowSceneBridge();
	(void)[SimpleSceneDelegate class];
	ffi::start_app();
	return 0;
}
