# v3 laptop 3-bitboard, node_cap 20000, W Iter40, deterministik (tanpa jam)
import json,os,sys,urllib.request as U
M32=0xFFFFFFFF
MATE=100000
MP=96
W=[155,82,76,3,1,10,3,4,14,6,5,14]
R=[q>>2 for q in range(32)]
F=[((q&3)<<1)|((q>>2)&1) for q in range(32)]
BK=[[0]*32 for _ in range(4)]
JB,JW,JK=[[]for _ in range(32)],[[]for _ in range(32)],[[]for _ in range(32)]
DT=[[0]*32 for _ in range(32)]
EP=[0]*32
for q in range(32):
  r,f=R[q],F[q];EP[q]=3-min(f,7-f)-min(r,7-r)
  for q2 in range(32):DT[q][q2]=7-max(abs(r-R[q2]),abs(f-F[q2]))
  for d,dr,df in((0,1,-1),(1,1,1),(2,-1,-1),(3,-1,1)):
    r1,f1=r+dr,f+df
    if 0<=r1<8 and 0<=f1<8:
      s1=(r1<<2)+(f1>>1);BK[d][s1]=q;r2,f2=r1+dr,f1+df
      if 0<=r2<8 and 0<=f2<8:
        s2=(r2<<2)+(f2>>1);p=(1<<s1,s2,1<<s2);JK[q].append(p);(JB if d<2 else JW)[q].append(p)
JB,JW,JK,BK=tuple(map(tuple,JB)),tuple(map(tuple,JW)),tuple(map(tuple,JK)),tuple(map(tuple,BK))
def s0(x):return((x&0xE0E0E0E)<<3)|((x&0xF0F0F0)<<4)
def s1(x):return((x&0xF0F0F0F)<<4)|((x&0x707070)<<5)
def s2(x):return((x&0xE0E0E00)>>5)|((x&0xF0F0F0F0)>>4)
def s3(x):return((x&0xF0F0F00)>>4)|((x&0x70707070)>>3)
SH,RV=(s0,s1,s2,s3),(s3,s2,s1,s0)
TS=1<<17;TM=TS-1;tk=[0]*TS;tv=[0]*TS;k0a=[0]*100;k1a=[0]*100;hi=[[0]*1024,[0]*1024]
def post(u,p,b):
  with U.urlopen(U.Request(u+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"}))as rs:return json.load(rs)
def eval_pos(b,w,k,sd,qt,ep):
  bm,bk,wm,wk=b&~k,b&k,w&~k,w&k
  nbm,nbk,nwm,nwk=bm.bit_count(),bk.bit_count(),wm.bit_count(),wk.bit_count()
  mt=(nbm-nwm)*100+(nbk-nwk)*W[0];pc=nbm+nbk+nwm+nwk
  sc=mt+(mt*(24-pc))//(W[1] if mt>=0 else W[2])
  for mb,mw,wt in((0xF00,0xF00000,2),(0xF000,0xF0000,5),(0xF0000,0xF000,9),(0xF00000,0xF00,14),(0xF000000,0xF0,21),(0x666600,0x666600,W[3]),(0x66000,0x66000,W[3]),(0x81818181,0x81818181,-W[4])):
    sc+=((bm&mb).bit_count()-(wm&mw).bit_count())*wt
  if nwm:sc+=(bm&10).bit_count()*W[5]+(bm&4).bit_count()*(W[5]//2)
  if nbm:sc-=(wm&0x50000000).bit_count()*W[5]+(wm&0x20000000).bit_count()*(W[5]//2)
  if bk or wk:
    for m,wt in((0x666600,5),(0x66000,4),(0x81818181,-4),(0x11000088,-4)):sc+=((bk&m).bit_count()-(wk&m).bit_count())*wt
  b0,b1,w2,w3=s0(b),s1(b),s2(w),s3(w)
  mb=(b0&ep).bit_count()+(b1&ep).bit_count()
  if bk:mb+=(s2(bk)&ep).bit_count()+(s3(bk)&ep).bit_count()
  mw=(w2&ep).bit_count()+(w3&ep).bit_count()
  if wk:mw+=(s0(wk)&ep).bit_count()+(s1(wk)&ep).bit_count()
  sc+=(mb-mw)*W[6]+(((b0|b1)&b).bit_count()-((w2|w3)&w).bit_count())*W[7]
  b6=bm&0xF000000
  if b6:sc+=((s0(b6)|s1(b6))&ep).bit_count()*W[8]
  w1=wm&0xF0
  if w1:sc-=((s2(w1)|s3(w1))&ep).bit_count()*W[8]
  if pc<=8 and abs(mt)>=80:
    wk_,la_,sg=(bk,w,1)if mt>0 else(wk,b,-1)
    if wk_:
      ls,m,es,ds=[],la_,0,0
      while m:lb=m&-m;m^=lb;sq=lb.bit_length()-1;ls.append(sq);es+=EP[sq]*W[9]
      m=wk_
      while m:
        lb=m&-m;m^=lb;dt=DT[lb.bit_length()-1];md=0
        for lq in ls:
          if dt[lq]>md:md=dt[lq]
        ds+=md*W[10]
      sc+=sg*(es+ds)
  cq=W[11]
  if qt>=cq:sc=(sc*(48-qt))//(48-cq)
  return sc if sd==0 else -sc
def gen_j(jm,th,k,sd,oc):
  o,sn=[],set();cm=0xF0000000 if sd==0 else 15;jman=JB if sd==0 else JW
  def dfs(st,sq,ik,tb,co,ct,tk):
    aj=False
    for mb,ln,lb in tb[sq]:
      if(ct&mb)and not(co&lb):
        aj=True;nt=tk|mb
        if not ik and(cm&lb):
          mv=(nt<<11)|1024|(ln<<5)|st
          if mv not in sn:sn.add(mv);o.append(mv)
        else:dfs(st,ln,ik,tb,co^mb,ct^mb,nt)
    if not aj and tk:
      mv=(tk<<11)|(sq<<5)|st
      if mv not in sn:sn.add(mv);o.append(mv)
  while jm:lb=jm&-jm;jm^=lb;sq=lb.bit_length()-1;ik=bool(k&lb);dfs(sq,sq,ik,JK if ik else jman,oc^lb,th,0)
  return o
def parse_mv(s,sd,k):
  fr=((int(s[1])-1)<<2)+((ord(s[0])-97)>>1);to=((int(s[-1])-1)<<2)+((ord(s[-2])-97)>>1);cp,pv=0,fr
  for i in range(2,len(s),2):
    nx=((int(s[i+1])-1)<<2)+((ord(s[i])-97)>>1);r0,r1=R[pv],R[nx]
    if abs(r0-r1)==2:cp|=1<<((((r0+r1)>>1)<<2)+(((F[pv]+F[nx])>>1)>>1))
    pv=nx
  return(cp<<11)|((1 if(not(k&(1<<fr))and((sd==0 and to>=28)or(sd==1 and to<4)))else 0)<<10)|(to<<5)|fr
def search_move(pt,pl,lm,pc=400,nc=20000):
  if len(lm)==1:return lm[0]
  ps=pt.split();sd0=0 if ps[1]=="b" else 1;qt0=int(ps[2]);b0=w0=k0=0
  for i,c in enumerate(ps[0]):
    if c!=".":
      bt=1<<i
      if c in"bB":b0|=bt
      else:w0|=bt
      if c in"BW":k0|=bt
  rm={}
  for ms in lm:
    mv=parse_mv(ms,sd0,k0)
    if mv not in rm:rm[mv]=ms
  for s in(0,1):
    hs=hi[s]
    for i in range(1024):hs[i]=0
  for i in range(100):k0a[i]=k1a[i]=0
  tk[:]=[0]*TS;tv[:]=[0]*TS
  pcs0=(b0|w0).bit_count();st=[0,False,0,0];cq=W[11]
  def ng(b,w,k,sd,qt,gp,dp,al,be,py,_st=st,_tk=tk,_tv=tv,_k0=k0a,_k1=k1a,_hi=hi,_sh=SH,_rv=RV,_bk=BK,_pc=pc,_nc=nc,_pcs=pcs0,_cq=cq):
    nd=_st[0]+1;_st[0]=nd
    if _st[2]and nd>=_nc:_st[1]=True;return 0
    if qt>=40:return 0
    oc=b|w;ep=(~oc)&M32;us,th=(b,w)if sd==0 else(w,b);ku=us&k
    f0i,f1i,b0i,b1i=(0,1,2,3)if sd==0 else(2,3,0,1)
    f0,f1,b0s,b1s=_sh[f0i],_sh[f1i],_sh[b0i],_sh[b1i];r0,r1,rb0,rb1=_rv[f0i],_rv[f1i],_rv[b0i],_rv[b1i]
    jm=r0(f0(us)&th&r0(ep))|r1(f1(us)&th&r1(ep))
    if ku:jm|=rb0(b0s(ku)&th&rb0(ep))|rb1(b1s(ku)&th&rb1(ep))
    ic=jm!=0
    if py>=MP or(dp<=0 and not ic):
      if not ic and not(((f0(us)|f1(us))&ep)or(ku and((b0s(ku)|b1s(ku))&ep))):return-MATE+py
      return 0 if gp>=_pc else eval_pos(b,w,k,sd,qt,ep)
    if dp<0:dp=0
    qb=qt if qt>=_cq else 0;lf=_pc-gp;lb=lf if lf<=30 else 0
    ky=(b<<65)|(w<<33)|(k<<1)|sd|(qb<<97)|(lb<<103)
    sl=((b*2654435761)^(w*2246822519)^(k*3266489917)^(sd*668265263)^(qb*374761393)^(lb*1274126177))&TM
    tmv=0
    if _tk[sl]==ky:
      v=_tv[sl];tmv=v>>28
      if py>0 and((v>>2)&127)>=dp and gp<_pc:
        ts=((v>>9)&0x7FFFF)-200000
        if ts>MATE-MP:ts-=py
        elif ts<-MATE+MP:ts+=py
        tf=v&3
        if tf==1 or(tf==2 and ts>=be)or(tf==3 and ts<=al):return ts
    if ic:mvs=gen_j(jm,th,k,sd,oc)
    else:
      mvs=[];cm=0xF0000000 if sd==0 else 15
      for m,bk in((f0(us)&ep,_bk[f0i]),(f1(us)&ep,_bk[f1i])):
        while m:l=m&-m;m^=l;to=l.bit_length()-1;fr=bk[to];mvs.append((1024 if(not(k&(1<<fr))and(cm&l))else 0)|(to<<5)|fr)
      if ku:
        for m,bk in((b0s(ku)&ep,_bk[b0i]),(b1s(ku)&ep,_bk[b1i])):
          while m:l=m&-m;m^=l;to=l.bit_length()-1;mvs.append((to<<5)|bk[to])
    n=len(mvs)
    if n==0:return-MATE+py
    if gp>=_pc:return 0
    ex=1 if(n==1 and 0<py<24)else 0;ka,kb=_k0[py],_k1[py]
    if n>1:
      hs=_hi[sd];sm=[]
      for mv in mvs:
        if mv==tmv:ok=100000000
        else:
          cp=mv>>11
          if cp:ok=50000000+cp.bit_count()*10+(cp&k).bit_count()*4+((mv>>10)&1)
          elif mv&1024:ok=40000000
          elif mv==ka:ok=30000001
          elif mv==kb:ok=30000000
          else:ok=hs[mv&1023]
        sm.append((ok<<43)|mv)
      sm.sort(reverse=True);mvs=[x&0x7FFFFFFFFFF for x in sm]
    a0=al;bst=-MATE-1;bmv=mvs[0];ndp=dp-1+ex
    for ix,mv in enumerate(mvs):
      fr,to,cr,cp=mv&31,(mv>>5)&31,(mv>>10)&1,mv>>11;fb,tb=1<<fr,1<<to;wk_=k&fb;nq=0 if cp else qt+1
      if sd==0:nb,nw=(b^fb)|tb,w&~cp
      else:nb,nw=b&~cp,(w^fb)|tb
      nk=k&~cp
      if wk_:nk=(nk^fb)|tb
      elif cr:nk|=tb
      if ix==0:sc=-ng(nb,nw,nk,sd^1,nq,gp+1,ndp,-be,-al,py+1)
      else:
        rd=1 if(not ic and not cr and ndp>=3 and ix>=3 and mv!=ka and mv!=kb and _pcs>6)else 0
        sc=-ng(nb,nw,nk,sd^1,nq,gp+1,ndp-rd,-al-1,-al,py+1)
        if not _st[1]and sc>al and(rd or sc<be):sc=-ng(nb,nw,nk,sd^1,nq,gp+1,ndp,-be,-al,py+1)
      if _st[1]:return 0
      if sc>bst:bst,bmv=sc,mv
      if sc>al:al=sc
      if al>=be:
        if not cp and not cr:
          if _k0[py]!=mv:_k1[py],_k0[py]=_k0[py],mv
          hs=_hi[sd];hs[mv&1023]=min(hs[mv&1023]+dp*dp+1,20000000)
        break
    tss=bst+py if bst>MATE-MP else(bst-py if bst<-MATE+MP else bst)
    tf=3 if bst<=a0 else(2 if bst>=be else 1)
    _tk[sl]=ky;_tv[sl]=(bmv<<28)|((tss+200000)<<9)|(dp<<2)|tf
    if py==0:_st[3]=bmv
    return bst
  bmv=next(iter(rm));psc=0
  for d in range(1,36):
    st[1]=False;st[2]=0 if d==1 else 1
    lo,hi_=(psc-35,psc+35)if d>=4 else(-MATE-1,MATE+1)
    while True:
      sc=ng(b0,w0,k0,sd0,qt0,pl,d,lo,hi_,0)
      if st[1]:break
      if sc<=lo and lo>-MATE:lo=-MATE-1;continue
      if sc>=hi_ and hi_<MATE:hi_=MATE+1;continue
      bmv=st[3];psc=sc;break
    if st[1]or psc>=MATE-MP or psc<=-MATE+MP:break
  return rm[bmv]
def main():
  u=os.environ.get("MAKEFUN_ENV_URL")or sys.exit("MAKEFUN_ENV_URL is not set")
  while True:
    g=post(u,"/game",{})
    if g["status"]=="done":break
    while g["status"]=="your_move":
      mv=search_move(g["position"],g["plies"],g["legal_moves"],g.get("max_plies",400))
      g=post(u,"/move",{"game":g["game"],"move":mv})
if __name__=="__main__":main()
