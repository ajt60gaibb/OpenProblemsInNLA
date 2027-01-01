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
main='#244F92'
def best(x,y):
 a=np.stack([np.ones_like(x),x,y,np.full_like(x,2.)])
 D=np.array([np.prod([a[i]-a[j] for j in range(4) if j!=i],axis=0) for i in range(4)])
 with np.errstate(divide='ignore'):
  return (1/a).sum(0)/(a.prod(0)*np.linalg.norm(1/D,axis=0))
x,y=np.meshgrid(*[np.linspace(1.,2.,181)]*2);z=best(x,y)
fig,(a,b)=plt.subplots(1,2,figsize=(6.55,2.38),gridspec_kw={'width_ratios':[1,1.35],'wspace':.67})
a.set_title('a   Four-node error')
field=a.pcolormesh(x,y,z,vmin=0,vmax=.045,cmap='cividis',shading='auto',rasterized=True)
co=a.contour(x,y,z,levels=[.01,.02,.03],colors='white',linewidths=.6)
bar=fig.colorbar(field,ax=a,fraction=.055,pad=.055,ticks=[0,.02,.04])
bar.ax.tick_params(labelsize=8,length=0,pad=2)
a.plot([1,2],[1,2],c='white',lw=1,ls=':')
a.axhline(1.5,color='#FAF9F4',ls='--',lw=1.2);a.scatter([1.5],[1.5],s=22,c=alt,marker='D',zorder=5)
a.set(xlim=(1,2),ylim=(1,2),xticks=[1,1.5,2],yticks=[1,1.5,2],xlabel='Eigenvalue x',ylabel='Eigenvalue y',aspect='equal')
base(b);b.set_title('b   Section at y = 1.5')
b.plot(x[90],z[90],color=main)
b.scatter([1,1.5,2],[0]*3,zorder=4,c=alt,marker='D',s=22)
b.set(xlabel='Eigenvalue x',xticks=[1,1.25,1.5,1.75,2],xlim=(.974,2.026),ylim=(-.002,.043),yticks=[0,.01,.02,.03,.04],ylabel='Best error in $\\mathcal{K}_3$')
b.annotate('x = y',xy=(1.5,.001),xytext=(1.5,.014),ha='center',fontsize=9,arrowprops=dict(arrowstyle='->',color=gray))
save('spectrum')
fig,ax=plt.subplots(figsize=(6.7,1.95))
ax.set(xlim=(-1.1,10.6),ylim=(-.93,4.78));ax.axis('off')
for j in range(4):
 for i in range(4):
  col=alt if i==j==3 else (main if i<=j else '#EDF0F3')
  ax.add_patch(Rectangle((j+.1,3-i),.87,.9,facecolor=col))
  if i<=j:label(ax,j+.535,3.47-i,'•' if i!=3 else r'$\ast$','white',fontsize=13)
  else:label(ax,j+.535,3.47-i,'0',gray,fontsize=8)
 label(ax,j+.54,4.36,r'$v_'+str(j)+'$',fontsize=12)
 label(ax,-.36,3.45-j,'Row '+str(j+1),fontsize=8.5)
label(ax,2.08,-.54,'Before the fourth factor',fontsize=9,weight='bold')
for yy,c,lbl in [(3.27,main,r'$Qv_4+dh$'),(1.2,alt,r'$Rv_4+dg$')]:
 arrow(ax,4.08,.44,5.2,yy,c)
 label(ax,6.14,yy,lbl,c,fontsize=13)
 arrow(ax,7.06,yy,8.15,2.26,c)
label(ax,9.37,2.54,'Cross term',weight='bold',fontsize=9.5)
label(ax,9.37,1.79,r'$2v_4^\top(Rv_4+dg)$',fontsize=11.8)
label(ax,6.14,4.23,'Two transfers',fontsize=9,weight='bold')
label(ax,6.09,-.49,r'$d=-e_4^\top v_3/\rho_4$',fontsize=11)
save('boundary')
x=np.genfromtxt('data/cluster.csv',delimiter=',',names=True)
fig,(a,b)=plt.subplots(1,2,figsize=(6.65,2.32),gridspec_kw={'wspace':.33,'width_ratios':[1.6,1]})
for ax in (a,b):base(ax)
j=x['exponent'];a.set_title('a   Error at step three')
a.semilogy(j,x['best2'],color=gray,ls='--')
a.semilogy(j,x['best3'],color=main)
a.scatter(j,x['output3'],marker='o',facecolors='none',edgecolors=alt,s=27,linewidths=1.2,zorder=4)
a.set(xticks=[2,7,12,17,23],ylim=(1e-8,1.5),xlabel=r'Separation exponent $j$',ylabel='Absolute error')
a.text(15,.39,'Best in $\\mathcal{K}_2$',color=gray,fontsize=9)
a.text(13,.002,'Best in $\\mathcal{K}_3$',color=main,fontsize=9)
a.text(3,2e-6,'○  Binary32',color=alt,fontsize=9)
b.set_title('b   Relative to the optimum')
b.axhline(1,color=gray,ls='--',lw=1)
b.plot(j,x['output3']/x['best3'],color=alt,marker='o',ms=3.6)
b.set(xticks=[2,9,16,23],ylim=(.75,1.82),yticks=[.8,1,1.2,1.4,1.6,1.8],xlabel=r'Separation exponent $j$')
b.text(2.4,1.59,'Output error / best\nerror in $\\mathcal{K}_3$',color=alt,fontsize=9)
save('cluster')


fig,(a,b)=plt.subplots(1,2,figsize=(6.65,2.15),gridspec_kw={'wspace':.25})
z=np.loadtxt('data/normal.csv',delimiter=',',skiprows=1,usecols=(1,2,3,4))*1e7
y,e,d,h=z[1]
a.axis('off');a.set(xlim=(-.48,1.68),ylim=(-.31,2.18),aspect='equal')
a.axhline(0,color=ink);a.plot([0,0,h,h],[0,y,d,0],color=gray,ls='--',lw=1)
a.plot([0,h],[y,d],color=alt)
for u,v,lab in [(0,y,'Target'),(0,0,'Best fit'),(h,d,'Output')]:
 a.plot(u,v,'o',color=main,ms=5);a.text(u+.06,v+.045 if v else -.21,lab,fontsize=8)
a.text(-.09,.84,f'{y:.3f}',ha='right',color=main,fontsize=8)
a.text(.43,1.08,f'{e:.3f}',color=alt,fontsize=8)
a.text(h+.08,.06,f'{d:.3f}',color=gray,fontsize=8)
a.set_title('a   Near collision')
b.set_title('b   Equal eigenvalues')
b.axis('off');b.set(xlim=(-.12,.42),ylim=(-.1,.15))
b.axhline(0,color=ink);v=z[-1,1]
b.plot([0,v],[0,0],color=alt,lw=3)
for u,lab in [(0,'Target = best fit'),(v,'Output')]:
 b.plot(u,0,'o',color=main);label(b,u,-.023,lab,fontsize=8.5)
label(b,v/2,.022,f'{v:.3f}',alt,fontsize=9)
label(b,v/2,.088,'Both points lie in '+r'$\mathcal{K}_3$',fontsize=9.5)
save('normal')
