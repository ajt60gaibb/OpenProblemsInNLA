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
main='#006A60'
fig,(a,b,c)=plt.subplots(1,3,figsize=(6.55,1.94),gridspec_kw={'wspace':.32,'width_ratios':[1,1,1.4]})
u,v=np.meshgrid(*[np.linspace(-1.6,1.6,250)]*2)
for ax,r,title in ((a,1,'a   Gram form'),(b,.5,'b   Solve form')):
 ax.set_title(title);ax.set_aspect('equal')
 ax.axvline(0,color=pale,lw=.8);ax.axhline(0,color=pale,lw=.8)
 ax.contour(u,v,u*u+2*r*u*v+v*v,levels=[.25,1,2],colors=[alt,main,ink],linewidths=[1.15,1.7,1.25])
 ax.set(xticks=[-1,0,1],yticks=[-1,0,1],xlabel=r'$z_1$')
 ax.tick_params(length=0)
a.set_ylabel(r'$z_2$')
base(c);c.set_title('c   Least eigenvalue')
t=np.linspace(0,1)
c.plot(t,1-t,c=alt,ls='--');c.plot(t,1-t/2,c=main)
c.scatter([1,1],[0,.5],c=[alt,main],zorder=4)
c.text(.61,.8,'Solve',color=main);c.text(.18,.28,'Gram',color=alt)
c.set(xticks=[0,.5,1],yticks=[0,.5,1],xlabel=r'Column correlation $r$',ylim=(-.05,1.08))
save('coercivity')
fig,axes=plt.subplots(1,4,figsize=(6.85,1.82),gridspec_kw={'wspace':.34})
for ax,num,title,foot in zip(axes,range(4),['Gram','Stored solve','Difference','Extraction'],[r'$Q^\top Q$',r'$B$',r'$B-Q^\top Q$',r'$\mathrm{up}((B-Q^\top Q)R)$']):
 ax.set(xlim=(0,3),ylim=(-.94,3.54));ax.set_aspect('equal');ax.axis('off')
 label(ax,1.5,3.35,title,fontsize=9.6,weight='bold')
 for i,j in np.ndindex(3,3):
  color,txt=([[(ink,'I'),(main,'L'),(alt,'U')],[(ink,'I'),(main,'L'),(pale,'0')],[(pale,'0'),(pale,'0'),(alt,'−U')],[(pale,'0'),(pale,'0'),(alt,'−UR')]][num][0 if i==j else 1 if i>j else 2])
  ax.add_patch(Rectangle((j+.018,2-i),.96,.965,fc=color))
  label(ax,j+.5,2.48-i,txt,gray if color==pale else 'white',fontsize=8.5)
 label(ax,1.5,-.51,foot,fontsize=10.4)
save('triangle')
x=np.genfromtxt('data/paired.csv',delimiter=',',names=True)
fig,(a,b)=plt.subplots(1,2,figsize=(6.85,2.52),gridspec_kw={'wspace':.36})
for ax in [a,b]:
 base(ax);ax.set(xlabel=r'Target $\log_{10}\kappa_2$',xticks=[0,1,2,3,4,5,6])
a.set_title('a   Orthogonality loss');b.set_title('b   Scaled triangular residual')
a.set_yscale('log')
a.plot(np.arange(7),2**-24*10.**np.arange(7),color=gray,lw=1,ls='--')
a.text(1.7,.003,r'$u\kappa_2$',color=gray,fontsize=11)
for w,marker,col,off in [(1,'s',ink,-.12),(4,'o',main,.12)]:
 for ax,key in [(a,'loss'),(b,'scaled_UR')]:
  vals=np.array([x[key][(x['power']==j)&(x['width']==w)] for j in range(7)])
  l,m,r=np.quantile(vals,[.1,.5,.9],axis=1)
  ax.errorbar(np.arange(7)+off,m,yerr=(m-l,r-m),lw=1,linestyle='none',marker=marker,ms=4,capsize=2,color=col,mfc='white' if w==1 else col,label='Width '+str(w))
b.set_ylabel(r'$\|UR\|_2/(u\,\|X\|_2)$',labelpad=1)
b.set(ylim=(.42,2.58));b.legend(fontsize=8,loc='upper left',ncol=2,columnspacing=.9,handletextpad=.1)
a.set_ylabel(r'$\|I-Q^\top Q\|_2$')
save('paired')

