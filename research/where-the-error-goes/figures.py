# Nima Sahraneshinsamani
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from matplotlib.patches import Rectangle
from matplotlib.colors import LinearSegmentedColormap
P=Path('figures');P.mkdir(exist_ok=True)
ink='#142F47'; sea='#007C79'; orange='#BD492B'; grey='#527188';light='#D6E4E7'
mpl.rcParams.update({'font.family':'Lato','font.size':10,'text.color':ink,'axes.labelcolor':ink,'axes.edgecolor':light,'xtick.color':grey,'ytick.color':grey,'pdf.fonttype':42,'mathtext.fontset':'stix','axes.spines.right':False,'axes.spines.top':False})
def save(name):
 plt.savefig(P/(name+'.pdf'),bbox_inches='tight',pad_inches=.05,metadata={'Author':'Nima Sahraneshinsamani','Creator':'Matplotlib'});plt.close()
def delta(x,y):
 a=np.stack([np.ones_like(x),x,y,np.full_like(x,2.)])
 D=np.array([np.prod([a[i]-a[j] for j in range(4) if j!=i],axis=0) for i in range(4)])
 with np.errstate(divide='ignore'):
  return (1/a).sum(0)/(a.prod(0)*np.linalg.norm(1/D,axis=0))
n=72
x,y=np.meshgrid(*[np.linspace(1.,2.,n+1)]*2);z=delta(x,y)
assert abs(delta(np.array(1+2**-21),np.array(1.5))-1.779531214460269e-7)<1.e-16
print('mesh maximum',z.max())
cmap=LinearSegmentedColormap.from_list('sea',[ink,'#126890','#07928F','#70C9A6','#F3C657'])
fig,ax=plt.subplots(figsize=(7.1,3.54))
def proj(a,b,c=0):return np.array([a-b,.32*(a+b-2)+c*.64/z.max()])
def line(a,b,**kw):ax.plot(*np.array([a,b]).T,**kw)
for i in [.5,1]:
 for j in [0,1]:
  pos=proj(1+i,1) if j else proj(1,1+i)
  ax.text(pos[0]+(.07 if j else -.07),pos[1]-.055,str(1+i),ha='center',color=grey,fontsize=9)
for j in range(5):
 h=j*.01
 line(proj(1,2,h),proj(2,2,h),lw=.65,c=light,zorder=0)
 line(proj(2,1,h),proj(2,2,h),lw=.65,c=light,zorder=0)
 ax.text(-1.04,.32+h*.64/z.max(),f'{h:.2f}',ha='right',va='center',color=grey,fontsize=9)
xyz=proj(x,y,z).transpose(1,2,0)
cells=[];colors=[]
for i,j in sorted(np.ndindex(n,n),key=lambda p:-sum(p)):
 cells.append(xyz[[i,i+1,i+1,i],[j,j,j+1,j+1]])
 colors.append(cmap(z[i:i+2,j:j+2].mean()/z.max()))
ax.add_collection(PolyCollection(cells,facecolors=colors,edgecolors='#ffffff66',linewidths=.19))
ax.text(-1.04,1.04,'Best error',ha='center',weight='bold',fontsize=10)
ax.text(-.57,-.056,'Eigenvalue y',rotation=-17.8,ha='center',weight='bold')
ax.text(.57,-.056,'Eigenvalue x',rotation=17.8,ha='center',weight='bold')
ax.text(0,-.028,'1',ha='center',color=grey,fontsize=9)
ax.annotate('x = y',xy=(0,.08),xytext=(0,-.103),ha='center',color=orange,arrowprops=dict(arrowstyle='-',color=orange,shrinkB=1,shrinkA=19))
ax.set(xlim=(-1.19,1.14),ylim=(-.19,1.1));ax.set_aspect('equal');ax.axis('off')
save('surface')
fig,axes=plt.subplots(1,3,figsize=(7.25,1.8))
for ax,title,mode in zip(axes,['Measured Gram matrix','Lower solve','Surviving product'],['G','B','U']):
 ax.set(xlim=(0,4),ylim=(0,4));ax.axis('off');ax.set_aspect('equal')
 ax.set_title(title,fontsize=10,weight='bold')
 for i,j in np.ndindex(4,4):
  a,b=(i,j) if i<j else (j,i)
  if i==j:c,label=(ink,'I + D' if mode=='G' else 'I') if mode!='U' else ('#EDF2F3','')
  elif i>j:c,label=(sea,'L') if mode!='U' else ('#EDF2F3','')
  else:c,label=(orange,'U' if mode=='G' else 'UR') if mode!='B' else ('#EDF2F3','')
  ax.add_patch(Rectangle((j,3-i),1,1,facecolor=c,edgecolor='white',linewidth=1.7))
  ax.text(j+.5,3.5-i,label,ha='center',va='center',color='white',fontsize=8)
fig.subplots_adjust(wspace=.3)
save('blocks')
fig,ax=plt.subplots(figsize=(7.2,2.1));ax.axis('off')
pos=[(0,.1),(1.32,.1),(2.72,.8),(2.72,-.6),(4.1,.1),(5.5,.1)]
for a,b in [(0,1),(1,2),(1,3),(2,4),(3,4),(4,5)]:
 ax.annotate('',xy=pos[b],xytext=pos[a],arrowprops=dict(arrowstyle='-|>',shrinkA=14,shrinkB=14,lw=1.7,color=orange if b==5 else sea))
for i,(X,Y) in enumerate(pos):
 ax.scatter(X,Y,s=470,marker='o' if i in (0,2,3,5) else 's',color=ink,zorder=3)
 ax.text(X,Y,['r₀','c₁','r₂','r₃','c₄','r₅'][i],va='center',ha='center',color='white',fontsize=11)
ax.annotate('',xy=pos[1],xytext=(1.32,1),arrowprops=dict(arrowstyle='-|>',color=orange,lw=1.7,shrinkB=14,linestyle='--'))
ax.text(1.32,1,'External noise',color=orange,ha='center',va='bottom',weight='bold')
ax.text(4.82,.48,'Same output edge',ha='center',weight='bold',color=orange)
ax.text(0,-.45,'Row',ha='center');ax.text(1.32,-.45,'Column',ha='center')
ax.set(xlim=(-.35,5.9),ylim=(-.95,1.28))
save('paths')
def axesstyle(ax):
 ax.grid(axis='y',color=light,linewidth=.7);ax.set_axisbelow(True);ax.tick_params(length=0,pad=5)
fig,ax=plt.subplots(figsize=(6.95,2.35))
a=np.loadtxt('results/IE-47-screen.py.txt',skiprows=1)
for b,c,marker in [(1,ink,'o'),(2,sea,'s'),(4,orange,'^')]:
 u=a[(a[:,0]==24)&(a[:,1]==b)]
 ax.loglog(u[:,2],u[:,3]*2**-24*u[:,2],color=c,marker=marker,label='Width '+str(b),lw=1.5,markersize=5)
ax.loglog([1,1e5],[2**-24,1e5*2**-24],ls='--',color=grey,label=r'$u\kappa_2$')
axesstyle(ax);ax.set_xlabel('Condition number');ax.set_ylabel('Orthogonality loss');ax.legend(frameon=False,loc='center left',bbox_to_anchor=(1,.5))
save('condition')
fig,ax=plt.subplots(figsize=(6.85,2.32))
lines=[l for l in open('results/RA-25-screen.py.txt') if 'coarse/final' in l][::2]
import re
M=np.array([[float(x) for x in re.findall(r'\d+\.\d+(?:e[-+]\d+)?',l)] for l in lines])
print(M)
for i,col,tag in [(0,ink,'Layer estimate'),(1,sea,'After correction')]:
 xx=np.arange(1,5)+(-.09 if not i else .09)
 ax.vlines(xx,M[:,2+i],M[:,4+i],colors=col,lw=2)
 ax.scatter(xx,M[:,2+i],color=col,s=35,label=tag)
 ax.scatter(xx,M[:,4+i],color=col,s=55,marker='_')
 ax.scatter(xx,M[:,i],color='white',edgecolor=col,s=26,marker='D',zorder=3)
axesstyle(ax);ax.set_xticks(range(1,5));ax.set(xlim=(.5,4.5),ylim=(0,.82),xlabel='Elimination layers',ylabel='Squared error ratio  X / D')
ax.legend(frameon=False,loc='upper left',bbox_to_anchor=(1,.95));ax.text(1.04,.37,'Cap              95th percentile\nDiamond    Mean\nCircle          Median',transform=ax.transAxes,linespacing=1.6)
save('layers')
