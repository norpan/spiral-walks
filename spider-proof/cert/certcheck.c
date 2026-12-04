// Spider (NDFA), straight side: independent check of a certificate for the side lemma.
// Written 24 Nov 2026. Shares no code with closure.c.
//
// usage: certcheck PATTERNS WINDOWS.bin K [dump]
//    or: certcheck PATTERNS SEED.txt seed      (the compact certificate: see below)
//   PATTERNS     7 lines per row, "h,s" each: the static patterns S (h relative to the first line, s = flag)
//   WINDOWS.bin  closure.c's final window set: one 128-bit number per window, 17 base-64 digits, line -8 first,
//                digit = (h+16)*2+s, h relative to the Spider's ring
//   K            radius of the window the certificate uses (2..8). W_K = the windows cut down to lines -K..K.
//   dump         write W_K as text to stdout instead of checking
//   seed         SEED.txt holds one window of 17 lines, "h,s" each. W_8 is then built here: start with that window;
//                every window a checked case leads to is added and checked in turn, until none is new. So the
//                certificate is the patterns and one window, and the check is the same as for K = 8.
//
// MODEL. Lines are numbered along the side, clockwise positive; the Spider is on line 0 at ring 0.
// A line is (h, s): rings below h visited, ring h not, ring h+1 visited iff s = 1, rings above not.
// Move: among the 20 offsets (out, line) with max(|out|,|line|) = 2 or |out| = |line| = 1, the unvisited square with
// the lowest ring, and among those the largest line offset (clockwise = lower number). Landing on ring X of a
// line with height h: X = h fills the line (h+1, or h+2 and flag off if the flag was on); X = h+1 sets the flag.
//
// INVARIANT I(K):  (a) the lines -K..K are a window of W_K;
//                  (b) every 7 consecutive lines that all lie 3 or more lines from the Spider, on one side of
//                      it, are a pattern of S.
// CHECKED: for every window of W_K and every way to fill in the further lines that (b) allows, the move exists,
// lands with gap 0 or 1, and afterwards (a) and (b) hold again for every line the check knows.
// What (b) allows for lines not in the window: going out on the clockwise side, lines 3..j must be the first j-2
// lines of a pattern (j <= 9), and from line 10 on each 7 consecutive lines must be a pattern; the same mirrored on
// the other side. That is at least everything a real position can have, so the check is sound.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef long long ll;
#define LP 7
#define R 12
static int K;
// ---- sets ----
typedef struct { u64 *t; u64 cap, n; } Set64;
static u64 mix(u64 a){ a^=a>>33; a*=0xff51afd7ed558ccdULL; a^=a>>33; a*=0xc4ceb9fe1a85ec53ULL; a^=a>>33; return a; }
static void s64_init(Set64*s,u64 cap){ s->cap=cap; s->n=0; s->t=calloc(cap,8); }
static int s64_has(const Set64*s,u64 k){ u64 j=mix(k)&(s->cap-1); while(s->t[j]){ if(s->t[j]==k) return 1; j=(j+1)&(s->cap-1); } return 0; }
static void s64_add(Set64*s,u64 k){ u64 j=mix(k)&(s->cap-1); while(s->t[j]){ if(s->t[j]==k) return; j=(j+1)&(s->cap-1); } s->t[j]=k; s->n++; }
static u128 *WT; static u64 wcap; static ll wn; static int GEN=0; static u128 *list; static ll nl=0, listcap=0;
static u64 mix128(u128 k){ return mix((u64)k ^ mix((u64)(k>>64))); }
static int w_has(u128 k){ u64 j=mix128(k)&(wcap-1); while(WT[j]){ if(WT[j]==k) return 1; j=(j+1)&(wcap-1); } return 0; }
static int w_add(u128 k){ u64 j=mix128(k)&(wcap-1); while(WT[j]){ if(WT[j]==k) return 0; j=(j+1)&(wcap-1); } WT[j]=k; wn++; return 1; }
// part of a pattern: n lines starting at h[0]; kind 0 = whole pattern, 1 = first n lines of one, 2 = last n lines of one
static Set64 PS;
static u64 pkey(const int*h,const int*s,int n,int kind){ u64 k=0; for(int i=0;i<n;i++){ int d=h[i]-h[0]; if(d<-16||d>15) return 0; k=k*64+(u64)((d+16)*2+s[i]); } return k | ((u64)(kind*8+n)<<56) | (1ULL<<63); }
static int p_has(const int*h,const int*s,int n,int kind){ u64 k=pkey(h,s,n,kind); return k&&s64_has(&PS,k); }
// ---- one position ----
static int H[2*R+1], S[2*R+1];              // lines -R..R at index +R
static ll nwin, ncases, fail[8]; static int shown;
static const char*FN[]={"","trapped","gap of 2 or more","height out of range","new static pattern not in S","new window not in W_K"};
static void show(int f,int w,int X,int lo,int hi){ fail[f]++; if(shown++<6){ printf("  FAIL %s; move to line %d ring %d; lines %d..%d before the move:",FN[f],w,X,lo,hi); for(int j=lo;j<=hi;j++) printf(" %d%s",H[j+R],S[j+R]?"f":""); printf("\n"); } }
static void finish(int w,int X,int lo,int hi,int nh,int ns){
  // lines lo..hi are known; line w holds the new value (nh, ns)
  ncases++;
  int oh=H[w+R], os=S[w+R]; H[w+R]=nh; S[w+R]=ns; int bad=0;
  // 7-line runs that have become static: all lines <= w-3 or all >= w+3, and not static before
  for(int u=lo;u+LP-1<=hi&&!bad;u++){ int a=u,b=u+LP-1; int now=(b<=w-3)||(a>=w+3), before=(b<=-3)||(a>=3); if(!now||before) continue;
    if(!p_has(&H[a+R],&S[a+R],LP,0)) bad=4; }
  if(!bad){ u128 k=0; for(int j=w-K;j<=w+K;j++){ int h=H[j+R]-X; if(h<-16||h>15){ bad=3; break; } k=k*64+(u128)((h+16)*2+S[j+R]); } if(!bad&&!w_has(k)){ if(GEN){ if(nl>=listcap){ fprintf(stderr,"too many windows\n"); exit(3); } w_add(k); list[nl++]=k; } else bad=5; } }
  H[w+R]=oh; S[w+R]=os;
  if(bad) show(bad,w,X,lo,hi); }
static void fill_right(int j,int hi,int w,int X,int lo,int nh,int ns);
static void fill_left(int j,int lo,int w,int X,int hi,int nh,int ns){        // assign lines j, j-1, ..., lo
  if(j<lo){ fill_right(K+1,hi,w,X,lo,nh,ns); return; }
  for(int d=-12;d<=12;d++) for(int s=0;s<=1;s++){ H[j+R]=H[j+1+R]+d; S[j+R]=s; int ok;
    if(j>=-9) ok=p_has(&H[j+R],&S[j+R],-3-j+1,(-3-j+1)==LP?0:2); else ok=p_has(&H[j+R],&S[j+R],LP,0);
    if(ok) fill_left(j-1,lo,w,X,hi,nh,ns); } }
static void fill_right(int j,int hi,int w,int X,int lo,int nh,int ns){       // assign lines j, j+1, ..., hi
  if(j>hi){ finish(w,X,lo,hi,nh,ns); return; }
  for(int d=-12;d<=12;d++) for(int s=0;s<=1;s++){ H[j+R]=H[j-1+R]+d; S[j+R]=s; int ok;
    if(j<=9) ok=p_has(&H[3+R],&S[3+R],j-2,(j-2)==LP?0:1); else ok=p_has(&H[j-LP+1+R],&S[j-LP+1+R],LP,0);
    if(ok) fill_right(j+1,hi,w,X,lo,nh,ns); } }
static int MO[20][2];
static void process(u128 key){
  nwin++;
  for(int j=K;j>=-K;j--){ int c=(int)(key%64); key/=64; H[j+R]=c/2-16; S[j+R]=c%2; }
  int bo=99,bw=-99;
  for(int i=0;i<20;i++){ int o=MO[i][0], w=MO[i][1]; int h=H[w+R]; int vis=(o<h)||(S[w+R]&&o==h+1); if(!vis&&(o<bo||(o==bo&&w>bw))){ bo=o; bw=w; } }
  if(bo==99){ show(1,0,0,-K,K); return; }
  int w=bw,X=bo,h=H[w+R],s=S[w+R],gap=X-h,nh,ns;
  if(gap==0){ nh=s?h+2:h+1; ns=0; } else if(gap==1&&!s){ nh=h; ns=1; } else { show(2,w,X,-K,K); return; }
  int lo=-K, hi=K;
  if(w>0){ lo=-8<-K?-8:-K; hi=K+w; } else if(w<0){ lo=-K+w; hi=8>K?8:K; }
  fill_left(-K-1,lo,w,X,hi,nh,ns); }
int main(int argc,char**argv){
  if(argc<4){ fprintf(stderr,"usage: certcheck PATTERNS WINDOWS.bin K [dump]\n"); return 1; }
  if(!strcmp(argv[3],"seed")){ GEN=1; K=8; } else K=atoi(argv[3]);
  int dump=argc>4; if(K<2||K>8) return 1;
  { int n=0; for(int o=-2;o<=2;o++) for(int w=-2;w<=2;w++){ int a=o<0?-o:o,b=w<0?-w:w; if((a>b?a:b)==2||(a==1&&b==1)){ MO[n][0]=o; MO[n][1]=w; n++; } } }
  s64_init(&PS,1<<18); FILE*f=fopen(argv[1],"r"); char line[1024]; int np=0, npf=0;
  while(fgets(line,sizeof line,f)){ int h[LP],s[LP],n; char*p=line; int ok=1; for(int i=0;i<LP;i++){ if(sscanf(p,"%d,%d%n",&h[i],&s[i],&n)!=2){ ok=0; break; } p+=n; } if(!ok) continue; np++; int fl=0; for(int i=0;i<LP;i++) fl|=s[i]; npf+=fl;
    s64_add(&PS,pkey(h,s,LP,0)); for(int n2=1;n2<LP;n2++){ s64_add(&PS,pkey(h,s,n2,1)); s64_add(&PS,pkey(h+LP-n2,s+LP-n2,n2,2)); } }
  fclose(f);
  if(GEN){ wcap=1ULL<<26; WT=calloc(wcap,16); listcap=30000000; list=malloc((size_t)listcap*16);
    f=fopen(argv[2],"r"); u128 k=0; for(int j=0;j<17;j++){ int h,s2; if(fscanf(f,"%d,%d",&h,&s2)!=2||h<-16||h>15) return 1; k=k*64+(u128)((h+16)*2+s2); } fclose(f); w_add(k); list[nl++]=k;
    printf("patterns %d (%d with a flag); one seed window of 17 lines\n",np,npf); fflush(stdout);
    for(ll i=0;i<nl;i++) process(list[i]);
    printf("windows built and checked %lld, cases %lld\n",nwin,ncases);
    ll tot=0; for(int i=1;i<6;i++){ tot+=fail[i]; if(fail[i]) printf("  %-30s %lld\n",FN[i],fail[i]); }
    printf(tot?"CERTIFICATE REJECTED\n":"CERTIFICATE ACCEPTED: the %lld windows and the %d patterns are preserved by every step, no trap, no gap of 2 or more\n",nl,np);
    return tot?2:0; }
  f=fopen(argv[2],"rb"); fseek(f,0,SEEK_END); ll nfull=ftell(f)/16; fseek(f,0,SEEK_SET);
  wcap=1; while(wcap<(u64)nfull*2+16) wcap<<=1; WT=calloc(wcap,16);
  u128 div=1; for(int i=0;i<8-K;i++) div*=64; u128 mod=1; for(int i=0;i<2*K+1;i++) mod*=64;
  list=malloc((size_t)nfull*16); nl=0;
  for(ll i=0;i<nfull;i++){ u128 k; if(fread(&k,16,1,f)!=1) return 1; u128 p=(k/div)%mod; if(w_add(p)) list[nl++]=p; }
  fclose(f);
  if(dump){ for(ll i=0;i<nl;i++){ u128 key=list[i]; int hh[17],ss[17]; for(int j=2*K;j>=0;j--){ int c=(int)(key%64); key/=64; hh[j]=c/2-16; ss[j]=c%2; } for(int j=0;j<=2*K;j++) printf("%d%s%s",hh[j],ss[j]?"f":"",j<2*K?" ":"\n"); } return 0; }
  printf("patterns %d (%d with a flag); windows of 17 lines read %lld; K = %d: W_K has %lld windows of %d lines\n",np,npf,nfull,K,nl,2*K+1); fflush(stdout);
  for(ll i=0;i<nl;i++) process(list[i]);
  printf("windows checked %lld, cases (window with further lines filled in) %lld\n",nwin,ncases);
  ll tot=0; for(int i=1;i<6;i++){ tot+=fail[i]; if(fail[i]) printf("  %-30s %lld\n",FN[i],fail[i]); }
  printf(tot?"CERTIFICATE REJECTED\n":"CERTIFICATE ACCEPTED: I(%d) is preserved by every step, no trap, no gap of 2 or more\n",K);
  return tot?2:0; }
