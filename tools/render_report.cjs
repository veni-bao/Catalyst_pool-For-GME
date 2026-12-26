const fs=require('fs'),path=require('path')
const md=require('markdown-it')({html:false,typographer:false}), kt=require('katex')
process.chdir(path.join(__dirname,'..','docs'))
const name='XY催化激活_学术报告',txt=fs.readFileSync(name+'.md','utf8').replace(/\r/g,'')
const mlist=[]
const pre=txt.replace(/\$\$([\s\S]*?)\$\$|\$([^$\n]+?)\$/g,(s,disp,inline)=>{
  const eq=(disp||inline).trim()
  const html=kt.renderToString(eq,{throwOnError:true,displayMode:!!disp,strict:'error',output:'htmlAndMathml'})
  return 'XXMATH'+(mlist.push(html)-1)+'ENDXX'
})
if(pre.includes('$'))throw Error('unparsed math')
let out=md.render(pre).replace(/<p>(XXMATH\d+ENDXX)<\/p>/g,'$1').replace(/XXMATH(\d+)ENDXX/g,(_,n)=>mlist[Number(n)])
out=out.replace(/<table>/g,'<div class="tablebox"><table>').replace(/<\/table>/g,'</table></div>')
out=out.replace(/<p><img src="(.*?)" alt="(.*?)"><\/p>\s*<p><em>(.*?)<\/em><\/p>/g,(_,u,t,c)=>'<figure><img alt="'+t+'" src="data:image/png;base64,'+fs.readFileSync(decodeURIComponent(u)).toString('base64')+'"><figcaption>'+c+'</figcaption></figure>')
const titles=['两条边与三方纠缠','池里为何只存一种边','归还与解耦','操作与观测约定','两格均匀池','单轮可见的线索','末池与整串历史','独立输出的要求','最高成功率','最优成败关联','四种载荷全保留','量子池的能力边界','有限容量的收益','选择性重置','容量与成本选择','复用界与研究增量']
let nav='',count=0
out=out.replace(/<h2>(\d\d)　([^<]+)<\/h2>/g,(_,n,title)=>{
if((Number(n)-1)%4===0)nav+='<div class="group">'+['物理任务','均匀池与多轮','最优调度与下界','资源与决策'][Math.floor((Number(n)-1)/4)]+'</div>'
nav+='<a href="#s'+n+'"><small>'+n+'</small>'+titles[count++]+'</a>'
return '<h2 id="s'+n+'"><span>'+n+'</span>'+title+'</h2>'})
out=out.replace('<h3>证据与复现','<h3 id="refs">证据与复现').replace('<h1>','<h1 id="top">').replace('有限催化剂池能复用多久？从三方纠缠激活到库存与重置的定量权衡','有限催化剂池能复用多久？<span>从三方纠缠激活到库存与重置的定量权衡</span>')
nav+='<a href="#refs">证据与复现</a>'
const dist=path.join(__dirname,'node_modules','katex','dist')
let css=fs.readFileSync(path.join(dist,'katex.min.css'),'utf8')
css=css.replace(/src:url\((fonts\/[^)]+\.woff2)\)[^}]+/g,(_,f)=>'src:url(data:font/woff2;base64,'+fs.readFileSync(path.join(dist,f)).toString('base64')+') format("woff2")')
const license=fs.readFileSync(path.join(dist,'..','LICENSE'),'utf8')
const design=fs.readFileSync(path.join(__dirname,'report.css'),'utf8')
const main='<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>有限催化剂池能复用多久？ · XY 催化激活</title><!-- '+license+' --><style>'+css+design+'</style></head><body><nav><a class="brand" href="#top">XY　/　GME 催化激活</a>'+nav+'</nav><main>'+out+'</main></body></html>'
fs.writeFileSync(name+'.html',main)
console.log('sections',count,'math',mlist.length,'figures',(out.match(/<figure>/g)||[]).length,'tables',(out.match(/<table>/g)||[]).length)
