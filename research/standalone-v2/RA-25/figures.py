# Nima Sahraneshinsamani
# Vector figures for the manuscript. Run from the directory containing the paper.
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Arc, FancyArrowPatch
from pathlib import Path
Path('figures').mkdir(exist_ok=True)
ink='#182C3C'; gray='#455B69'; pale='#DDE6EB'; alt='#AC461D'
mpl.rcParams.update({'font.family':'Lato','mathtext.fontset':'stix','font.size':10,'axes.labelcolor':ink,'text.color':ink,'xtick.color':gray,'ytick.color':gray,'axes.edgecolor':'#A6B4BC','pdf.fonttype':42,'axes.spines.top':False,'axes.spines.right':False,'axes.titlelocation':'left','axes.titleweight':'bold','axes.titlesize':10.4,'axes.titlepad':9,'axes.axisbelow':True,'lines.linewidth':1.65,'legend.frameon':False})
def save(id):
 plt.savefig('figures/'+id+'.pdf',bbox_inches='tight',pad_inches=.05,metadata={'Author':'Nima Sahraneshinsamani'})
 plt.close()
def base(ax):
 ax.grid(axis='y',color=pale,linewidth=.7);ax.tick_params(length=0,pad=5)
def label(ax,x,y,t,c=ink,**kw):
 ax.text(x,y,t,color=c,ha='center',va='center',**kw)
def arrow(ax,x,y,u,v,c=gray,**kw):
 ax.add_patch(FancyArrowPatch((x,y),(u,v),arrowstyle='-|>',mutation_scale=12,color=c,linewidth=1.35,**kw))
main='#654078'
fig,(a,b)=plt.subplots(1,2,figsize=(6.8,2.87),gridspec_kw={'width_ratios':[1,1.5],'wspace':.20})
for ax in (a,b):ax.axis('off')
M=np.array([[1,1,1,1,1],[0,0,1,0,0],[0,0,1,0,0]])
a.set(xlim=(-1,5.25),ylim=(-.5,3.9));a.set_aspect('equal')
for i,j in np.ndindex(M.shape):
 a.add_patch(Rectangle((j,2-i),.94,.94,fc=main if M[i,j] else '#E9EDF1'))
 label(a,j+.47,2.47-i,str(M[i,j]),'white' if M[i,j] else gray)
for i in range(3):label(a,-.52,2.47-i,'$r_'+str(i+1)+'$')
for j in range(5):label(a,j+.47,3.45,'$c_'+str(j+1)+'$')
a.set_title('a   A mask with seven entries')
b.set(xlim=(-.6,5.25),ylim=(-.45,3.8))
for l,title in enumerate(['b   Sequential order','c   Simultaneous layers']):
 v=2.1-2*l
 b.text(-.45,v+1.39,title,weight='bold',fontsize=10)
 for j in range(5):
  for i in range(3 if j==2 else 1):
   s=([0,1,4,2,3][j],v);t=([1.5,3.55,4.7][i],v+.92)
   if j==2 and (i!=0 or l==0):s,t=t,s
   flip=j==2 and i==0
   b.add_patch(FancyArrowPatch(s,t,arrowstyle='-|>',shrinkA=10,shrinkB=10,color=alt if flip else main,mutation_scale=12,lw=2.5 if flip else 1.2))
 for k,(xs,y) in enumerate([([0,1,4,2,3],v),([1.5,3.55,4.7],v+.92)]):
  for j,u in enumerate(xs):
   b.text(u,y,('$r_' if k else '$c_')+str(j+1)+'$',ha='center',va='center',color='white' if k else ink,bbox=dict(boxstyle='circle,pad=.13' if k else 'square,pad=.16',fc=ink if k else 'white',ec=ink),fontsize=10)
save('mask')
fig,a=plt.subplots(figsize=(6.75,2.16));a.axis('off');a.set(xlim=(-.7,6.1),ylim=(-1.26,2.1))
pos=[(0,0),(1.54,.8),(1.54,-.8),(3.36,0),(5.16,0)]
for j,k in [(0,1),(0,2),(1,3),(2,3),(3,4)]:
 arrow(a,*pos[j],*pos[k],c=alt if k==4 else main,shrinkA=14,shrinkB=14)
for i,(x,y) in enumerate(pos):
 row=i in [1,2,4]
 a.scatter(x,y,s=490,c=ink if row else 'white',edgecolors=ink,marker='o' if row else 's',zorder=3)
 label(a,x,y,[r'$c_1$',r'$r_2$',r'$r_3$',r'$c_4$',r'$r_5$'][i],'white' if row else ink,zorder=4,fontsize=12)
a.add_patch(FancyArrowPatch(pos[-1],pos[0],arrowstyle='-|>',shrinkA=15,shrinkB=15,connectionstyle='arc3,rad=.34',color=gray,ls='--',mutation_scale=12))
label(a,2.6,1.86,'Off-mask injection',fontsize=9.5,weight='bold')
label(a,4.31,-.42,'Shared output edge',alt,fontsize=9.5,weight='bold')
label(a,0,-.46,'Start',gray,fontsize=9)
save('paths')
x=np.genfromtxt('data/forest.csv',delimiter=',',skip_header=1,usecols=(2,3,4,5))
fig,axes=plt.subplots(1,2,figsize=(6.78,2.45),sharex=True,sharey=True,gridspec_kw={'wspace':.08})
for a,vals,title,col in zip(axes,(x[:256],x[256:]),('a   Dense off-mask noise','b   One off-mask entry'),(main,alt)):
 a.set_title(title);base(a)
 a.set_xscale('log');a.set(xlim=(.0035,.45),xticks=[.005,.01,.03,.1,.3],xticklabels=['.005','.01','.03','.1','.3'],yticks=[0,1,2,3],ylim=(-.55,3.55),xlabel='Squared error ratio  X / D')
 a.set_yticklabels(['163','83','43','Initial'])
 for j,Y in enumerate(vals.T):
  k=3-j
  q=np.quantile(Y,[.5,.95]);mu=Y.mean()
  a.plot(q,[k,k],lw=1.6,color=col);a.plot(q[0],k,marker='o',ms=6,color=col)
  a.plot(mu,k+.115,marker='D',ms=4.8,mfc='white',mec=ink)
  a.plot(q[1],k,marker='|',ms=12,color=col,mew=1.6)
axes[0].set_ylabel('Correction width')
save('forest')


z=np.loadtxt('data/chains.csv',delimiter=',',skiprows=1)
fig,(a,b)=plt.subplots(1,2,figsize=(6.75,2.18),gridspec_kw={'wspace':.4})
for ax in [a,b]:base(ax)
for m,col,sym in [(0,ink,'s'),(1,main,'o')]:
 for k in (2,4,6,8):
  q=z[(z[:,0]==k)&(z[:,1]==m)]
  lo,med,hi=np.quantile(q[:,3],[.1,.5,.9])
  a.errorbar(k+.18*(2*m-1),med,yerr=[[med-lo],[hi-med]],fmt=sym,color=col,mfc=col if m else 'white',capsize=3,ms=4,label=('Merged' if m else 'Separate') if k==2 else None)
  if m:
   r=abs(q[:,4]+q[:,5])/(abs(q[:,4])+abs(q[:,5]))
   b.step(np.sort(r),np.arange(1,257)/256,where='post',label=str(k),ls=['-',':','--','-.'][k//2-1],lw=1.3,color=[ink,alt,main,'#007669'][k//2-1])
a.set(yscale='log',xticks=[2,4,6,8],xlabel='Branch length k',ylabel='Terminal norm',ylim=(1e-14,.2))
a.legend(loc='lower left',fontsize=8,handlelength=1)
b.set(xlabel='Cancellation ratio',ylabel='Cumulative fraction',ylim=(0,1.05),xlim=(0,1.04))
b.legend(title='Length',fontsize=8,title_fontsize=8,loc='upper left',ncol=2,columnspacing=.7,handlelength=1.4)
a.set_title('a   Two terminal designs');b.set_title('b   Merged contributions')
save('chains')
