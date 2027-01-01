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
fig,(a,b)=plt.subplots(1,2,figsize=(6.6,2.03),gridspec_kw={'width_ratios':[1,1.5],'wspace':.28})
for ax in (a,b):ax.axis('off')
M=np.array([[1,1,1,1,1],[0,0,1,0,0],[0,0,1,0,0]])
a.set(xlim=(-1,5.25),ylim=(-.5,3.9));a.set_aspect('equal')
for i,j in np.ndindex(M.shape):
 a.add_patch(Rectangle((j,2-i),.94,.94,fc=main if M[i,j] else '#E9EDF1'))
 label(a,j+.47,2.47-i,str(M[i,j]),'white' if M[i,j] else gray)
for i in range(3):label(a,-.52,2.47-i,'$r_'+str(i+1)+'$')
for j in range(5):label(a,j+.47,3.45,'$c_'+str(j+1)+'$')
a.set_title('a   A mask with seven entries')
b.set(xlim=(-.6,5.25),ylim=(-.28,1.32));b.set_title('b   An order with at most one outgoing edge')
for i,j in zip(*M.nonzero()):
 A=([0,1,4,2,3][j],0);B=([1.5,3.5,4.65][i],1)
 if j==2:A,B=B,A
 arrow(b,*A,*B,c=main if j!=2 else alt,shrinkA=12,shrinkB=12)
for side in range(2):
 for i in range(5-2*side):
  x=([1.5,3.5,4.65] if side else [0,1,4,2,3])[i]
  b.scatter(x,side,s=360,color=ink if side else 'white',edgecolor=ink,marker='o' if side else 's',zorder=3)
  label(b,x,side,'$'+('r' if side else 'c')+'_'+str(i+1)+'$','white' if side else ink,fontsize=11,zorder=4)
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

