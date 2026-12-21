"""Generate an offline reader from the written and generated Lean exports."""

import argparse
import base64
import gzip
import json
import os
import re
from pathlib import Path
from urllib.parse import quote

START = "Core.app_from_facts"


def table(path, columns):
    with path.open(encoding="utf-8-sig") as src:
        if src.readline().rstrip("\n") != columns:
            raise ValueError(f"{path} expected a header of {columns!r}")
        for line in src:
            yield line.rstrip("\n").split("\t")


def statement(path):
    # Read only the first section, even for proofs tens of megabytes long.
    with path.open(encoding="utf-8-sig") as src:
        if src.readline() != "## Statement\n" or src.readline() != "\n":
            raise ValueError(f"Missing statement in {path}")
        lines = []
        for line in src:
            if line == "## Proof\n":
                if len(lines) < 2 or lines[-1] != "\n":
                    break
                return "".join(lines[:-1]).removesuffix("\n")
            lines.append(line)
    raise ValueError(f"Missing statement or proof separator in {path}")


def collect(folder):
    rows, names, files = [], {}, {}
    kinds = ["written"]
    if (folder / "generated").is_dir():
        kinds.append("generated")
    for kind in kinds:
        for file, name, facts in table(folder / kind / "index.tsv", "File\tTheorem\tFacts"):
            if not re.fullmatch(r"theorem-[0-9]+\.md", file) or not name:
                raise ValueError(f"Invalid index entry {kind}/{file} {name!r}")
            if (kind, file) in files or name in names:
                raise ValueError(f"Duplicate entry {kind}/{file} {name!r}")
            text = statement(folder / kind / file)
            names[name] = files[kind, file] = len(rows)
            rows.append(dict(kind=kind, file=file, name=name, facts=int(facts),
                             text=text, statement=[], proof=[]))
    for kind in kinds:
        for file, role, name in table(folder / kind / "references.tsv", "File\tRole\tConstant"):
            if role not in ("statement", "proof") or not name:
                raise ValueError(f"Invalid reference {kind}/{file} {role!r} {name!r}")
            # Index numbers are navigable. Other Lean constants remain verbatim.
            rows[files[kind, file]][role].append(names.get(name, name))
    if START not in names:
        raise ValueError(f"The index does not contain {START}")
    return rows


PAGE = r"""<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>AREST · Proof reader</title>
<style>
:root {color-scheme:light;--ink:#173634;--accent:#006254;--muted:#526565;--line:#cddbd6;
  font:16px/1.5 system-ui,sans-serif;color:var(--ink);background:#fafbf8}
* {box-sizing:border-box}
body {margin:0}
header {border-bottom:1px solid var(--line);background:white}
header div,main {max-width:84rem;margin:auto;padding:1rem 2rem}
header div,.row {display:flex;align-items:center;flex-wrap:wrap;gap:.7rem 1.4rem}
header a {text-decoration:none;font-size:1.15rem}
header strong {letter-spacing:.09em;margin-right:.75rem}
#totals {margin-left:auto}
small,#totals,#count,footer {color:var(--muted);font-size:.875rem}
main {display:grid;grid-template-columns:minmax(16rem,22rem) minmax(0,1fr);gap:clamp(2rem,5vw,5rem);padding-block:2rem}
a {color:var(--accent);text-underline-offset:.2em}
a:hover {text-decoration-thickness:2px}
:focus-visible {outline:3px solid #be6014;outline-offset:2px}
button,summary {cursor:pointer;color:var(--accent);font-weight:600}
input,button,select {font:inherit;padding:.55rem .75rem;border:1px solid #a7bbb5;border-radius:.35rem;background:white;color:inherit}
input,select {width:100%;margin-top:.6rem}
button:hover {background:#e8f3ee}
aside {position:sticky;top:1rem;align-self:start;min-width:0}
#count {margin:.75rem 0}
nav {max-height:calc(100vh - 18rem);overflow-y:auto;padding:.25rem 0}
nav a {display:block;text-decoration:none;padding:.55rem .65rem;border-left:3px solid transparent}
nav a:hover {background:#eef3ef}
nav a[aria-current] {background:#dfefe9;border-color:var(--accent);font-weight:650}
h1,h2,p {margin:0}
h1 {font-size:clamp(1.5rem,3vw,2.25rem);line-height:1.2;letter-spacing:-.02em;margin:.6rem 0 1rem}
h2 {font-size:1.1rem}
article,nav a,li {min-width:0;overflow-wrap:anywhere}
article>small {letter-spacing:.08em;text-transform:uppercase;font-weight:650}
section,footer {border-top:1px solid var(--line);margin-top:1.6rem;padding-top:1.2rem}
#text {white-space:pre-wrap;font:1.25rem/1.72 Georgia,serif;margin-top:.7rem}
#text a,button.symbol {color:var(--accent);text-decoration:underline;text-underline-offset:.15em}
#claims details {margin:.9rem 0;padding:.7rem 0;border-top:1px solid var(--line)}
#claims summary {font-weight:600}
#claims p {margin-top:.55rem;line-height:1.6;white-space:pre-wrap}
button.symbol {padding:0;background:transparent;border:0;font:inherit;text-align:left;overflow-wrap:anywhere}
button.symbol:hover {text-decoration-thickness:2px}
dialog {width:min(52rem,92vw);max-height:86vh;color:inherit;border:1px solid var(--line);
  padding:1.4rem;border-radius:.6rem;overflow-wrap:anywhere}
dialog::backdrop {background:rgba(9,31,30,.44)}
dialog pre {white-space:pre-wrap;padding:1rem;background:#f0f6f2;max-height:40vh;overflow:auto}
dialog p {margin:.5rem 0 1rem}
dialog .row {justify-content:space-between}
#bindings {width:min(60rem,94vw)}
#bindings input {margin:.8rem 0}
#bindings details {border-top:1px solid var(--line);padding:.5rem 0}
#bindings details[open] {padding-bottom:1rem}
#bindings summary {font-size:1.05rem;overflow-wrap:anywhere}
#bindings summary small {display:block;margin:.25rem 0 0 1.15rem;font-weight:400}
#bindings pre {margin:.6rem 0;font:1.15rem/1.5 Georgia,serif}
#bindings .examples {margin:.6rem 0;white-space:pre-line}
#matches {max-height:54vh;overflow:auto;padding-right:.5rem}
#bindingCount {font-size:.9rem;color:var(--muted)}
#meaning {border-left:3px solid var(--accent);padding-left:1rem;margin:.75rem 0}
#full {background:var(--accent);color:white;font-weight:600;padding:.6rem .9rem;border-radius:.35rem;text-decoration:none}
#full:hover {background:#004e42}
summary {padding:.5rem 0}
ul {padding-left:1.2rem;margin:.25rem 0 1rem}
li {margin:.35rem 0}
#refs details+details {border-top:1px solid var(--line)}
#refs details details summary {font-size:.9rem;color:var(--muted)}
#refs li small {margin-left:.6rem}
footer a {display:inline-block;margin-right:1rem;margin-top:.55rem}
@media(max-width:50rem) {
  header div,main {padding:1rem}
  #totals {margin:0}
  main {display:block}
  aside {position:static;border-bottom:1px solid var(--line);margin-bottom:1rem;padding-bottom:.45rem}
  nav {max-height:40vh}
  #text {font-size:1.15rem}
}
@media print {aside,header,#full,footer,#copy {display:none} main {display:block}}
</style>
<header><div><a href="#Core.app_from_facts"><strong>AREST</strong>Proof reader</a><span id="totals"></span>
<button id="openBindings" hidden>Metamodel readings</button></div></header>
<main>
<aside>
<details id="browse" open>
<summary>Find a theorem</summary>
<input id="query" type="search" placeholder="Search theorem names" aria-label="Search theorem names" autocomplete="off">
<select id="filter" aria-label="Theorem origin">
<option value="">All theorems</option><option value="written">Written</option><option value="generated">Generated</option>
</select>
<p id="count" role="status">Loading the index…</p>
<nav id="list" aria-label="Theorem results"></nav>
</details>
</aside>
<div>
<p id="message" role="status"></p>
<noscript>Open the indexes below or enable JavaScript to browse statements.</noscript>
<article hidden>
<small id="kind"></small>
<h1 tabindex="-1"></h1>
<div class="row"><a id="full">Open full proof ↗</a><small id="facts"></small></div>
<section><div class="row"><h2>Statement</h2><button id="copy">Copy statement</button><small role="status" id="notice"></small></div>
<p id="text"></p></section>
<section id="claims" hidden></section>
<section id="refs"></section>
</article>
<footer>
<p>Statements retain Lean’s named constants and argument order. Links follow direct references in the two theorem indexes. Other constants keep their original names.</p>
<a href="__DIR__/written/index.tsv">Written index</a>
<a href="__DIR__/generated/index.tsv">Generated index</a>
</footer>
</div>
</main>
<dialog id="declaration" aria-labelledby="symbol-name">
<div class="row"><small id="origin"></small><form method="dialog"><button>Close</button></form></div>
<h2 id="symbol-name"></h2>
<div id="meaning" hidden></div>
<div id="projections" hidden></div>
<pre id="source"></pre>
<strong>Type</strong><p id="domain"></p>
<div id="equation"><strong>Body</strong><div id="body"></div><button id="more" hidden>Show more</button></div>
</dialog>
<dialog id="bindings" aria-labelledby="heading">
<div class="row"><h2 id="heading">Metamodel readings</h2><form method="dialog"><button>Close</button></form></div>
<p>Role numbers follow the primary reading, starting at one. An alternate visits the same roles in a different order.</p>
<input type="search" id="findBinding" aria-label="Search metamodel readings" placeholder="Find a key, predicate, player, file or Lean definition">
<div class="row"><label><input style="width:auto" type="checkbox" id="fixed"> Fixed host relations only</label>
<span id="bindingCount" role="status"></span></div>
<div id="matches"></div>
</dialog>
<script id="data" type="application/octet-stream">__DATA__</script>
<script>
const $=s=>document.querySelector(s), fmt=n=>n.toLocaleString('en');
const make=(tag,text)=>{const a=document.createElement(tag); if(text!=null)a.textContent=text;return a};
const compact=matchMedia('(max-width:50rem)');
function decompress(data){
  const bin=atob(data);
  const bytes=new Uint8Array(bin.length);
  for(let i=0;i<bin.length;i++)bytes[i]=bin.charCodeAt(i);
  const stream=new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
  return new Response(stream);
}
async function start(){
  const payload=decompress($('#data').textContent);
  $('#data').remove();
  const [base,rows,glossary,relations]=await payload.json();
  const symbols=new Map(glossary.map(s=>[s.name,s]));
  const groups=new Map();
  for(const r of relations){
    if(!groups.has(r.key))groups.set(r.key,{key:r.key,rows:[],names:[]});
    const g=groups.get(r.key);
    g.rows.push(r);
    if(r.primary)g.primary=r;
  }
  for(const s of glossary)if(groups.has(s.literal))groups.get(s.literal).names.push(s.name);
  const ordered=[...groups.values()].sort((a,b)=>a.key.localeCompare(b.key));
  for(const g of ordered){
    g.search=[g.key,...g.names,...g.primary.players,g.primary.file,...g.rows.map(r=>r.reading)].join(' ').toLowerCase();
  }
  function binding(g,box){
    const p=g.primary;
    if(p.file)box.append(make('small','metamodel/'+p.file+' · line '+p.line),make('pre',p.source));
    else box.append(make('p','Reflected subtype link. The subtype shares its supertype’s identifier.'));
    box.append(make('strong','Primary roles'),make('p',p.players.map((v,i)=>(i+1)+' · '+v).join('     ')));
    for(const r of g.rows)if(!r.primary)box.append(make('strong','Alternate order · '+r.order.join(', ')),make('p',r.reading));
    if(g.names.length)box.append(make('strong','Lean definitions holding this key'),make('p',g.names.join(', ')));
    if(p.uses?.length){
      const uses=make('details');
      const list=make('small',p.uses.join('\n'));list.className='examples';
      uses.append(make('summary','Source references to the literal key'),list);box.append(uses);
    }
  }
  function bindings(){
    const q=$('#findBinding').value.trim().toLowerCase(),fixed=$('#fixed').checked;
    const hits=ordered.filter(g=>(!fixed||g.primary.required)&&g.search.includes(q));
    $('#bindingCount').textContent=fmt(hits.length)+' of '+fmt(ordered.length)+' relations';
    const view=$('#matches');view.replaceChildren();
    for(const g of hits){
      const item=make('details'),p=g.primary;
      const title=make('summary',p.reading.replaceAll(' - ','- '));
      title.append(make('small',g.key+(p.required?' · fixed host relation':p.subtype?' · subtype':'')));
      item.append(title);
      item.ontoggle=()=>{if(item.open&&item.children.length===1)binding(g,item)};
      item.open=hits.length===1;
      view.append(item);
    }
    view.scrollTop=0;
  }
  $('#openBindings').hidden=!groups.size;
  $('#openBindings').onclick=()=>{bindings();$('#bindings').showModal();$('#findBinding').focus()};
  $('#findBinding').oninput=$('#fixed').onchange=bindings;
  const names=new Map(),incoming=rows.map(()=>new Set());
  const lower=rows.map(r=>r.name.toLowerCase());
  const main='Core.app_from_facts';
  let written=0,current=-1;
  rows.forEach((r,i)=>{
    if(r.kind==='written')written++;
    names.set(r.name,i);
    for(const id of [...r.statement,...r.proof])if(typeof id==='number')incoming[id].add(i);
  });
  const writtenOnly=rows.length===written;
  $('#filter').hidden=writtenOnly;
  $('#totals').textContent=writtenOnly ? fmt(written)+' written theorems'
    : fmt(written)+' written · '+fmt(rows.length-written)+' generated';
  const link=i=>{const a=make('a',rows[i].name);a.href='#'+encodeURIComponent(rows[i].name);return a};
  let download;
  $('#declaration').onclose=()=>{
    if(download)URL.revokeObjectURL(download);
    download=null;
    $('#more').onclick=null;
    $('#body').replaceChildren();
  };
  function definition(name,label){
    const b=make('button',label),s=symbols.get(name);
    b.className='symbol';b.title='Inspect '+s.kind;
    b.onclick=()=>{
      $('#origin').textContent=s.kind+' · '+s.file+(s.line?' · line '+s.line:' · generated');
      $('#symbol-name').textContent=name;
      claims($('#projections'),[s],false);
      const detail=$('#meaning');
      detail.replaceChildren();detail.hidden=!groups.has(s.literal);
      if(!detail.hidden)binding(groups.get(s.literal),detail);
      $('#source').textContent=s.source;
      $('#source').hidden=!s.source;
      $('#domain').textContent=s.type;
        $('#equation').hidden=s.value==null&&!s.compressed;
      $('#body').textContent=s.value??'';
        const more=$('#more');
        more.hidden=!s.compressed;
        more.disabled=false;
        if(s.compressed){
          more.textContent='Load complete body';
          more.onclick=async()=>{
            more.disabled=true;
            try{
              const text=await decompress(s.compressed).text();
              if(!$('#declaration').open||$('#symbol-name').textContent!==name)return;
              const save=make('a','Save complete body as text');
              save.download=name+'.txt';
              save.href=download=URL.createObjectURL(new Blob([text],{type:'text/plain;charset=utf-8'}));
              const words=make('p');
              $('#body').replaceChildren(save,words);
              let i=0;
              more.onclick=()=>{
                let end=Math.min(i+32768,text.length);
                if(end<text.length&&/[\uD800-\uDBFF]/.test(text[end-1]))end++;
                words.append(text.slice(i,end));
                i=end;
                more.hidden=i===text.length;
                more.textContent='Show more';
              };
              more.onclick();
            } catch {
              $('#body').textContent='Unable to open this body. See definitions.json in the export.';
            } finally {more.disabled=false}
          };
        }
      if(!$('#declaration').open)$('#declaration').showModal();
    };
    return b;
  }
  function claims(box,records,interactive){
    box.replaceChildren();
    box.hidden=true;
    for(const record of records){
      if(!record?.obligations?.length)continue;
      box.hidden=false;
      box.append(make('h2','What '+record.name+' entails'));
      const list=record.obligations;
      for(const [i,claim] of list.entries()){
        const panel=make('details'),text=make('p');
        panel.open=i===0;
        panel.append(make('summary',claim.name.slice(record.name.length+1)),text);
        if(interactive)words(text,{text:claim.statement,statement:claim.references});
        else text.textContent=claim.statement;
        box.append(panel);
      }
    }
  }
  function words(text,row){
    const refs=new Set(row.statement.map(i=>typeof i==='number'?rows[i].name:i));
    text.replaceChildren();
    // Keep the original sentence intact for copying. Only link identifiers
    // present in the actual statement's direct dependencies.
    let at=0;
    for(const m of row.text.matchAll(/'((?:''|[^'])*)'/g)){
      const name=m[1];
      if(!refs.has(name)||/(?:variable|text|levels?|annotation) $/.test(row.text.slice(0,m.index)))continue;
      let node;
      if(symbols.has(name))node=definition(name,m[0]);
      else if(names.has(name)){node=link(names.get(name));node.textContent=m[0]}
      else continue;
      text.append(row.text.slice(at,m.index),node);at=m.index+m[0].length;
    }
    text.append(row.text.slice(at));
  }
  function results(){
    const q=$('#query').value.trim().toLowerCase(),kind=$('#filter').value;
    const matches=[];
    rows.forEach((r,i)=>{if((!kind||kind===r.kind)&&lower[i].includes(q))matches.push(i)});
    if(!q&&!kind)matches.unshift(...matches.splice(matches.indexOf(names.get(main)),1));
    const nav=$('#list');nav.replaceChildren();
    $('#count').textContent=matches.length?fmt(matches.length)+' results':'No matching names';
    let n=0;
    function more(){
      const stop=Math.min(n+60,matches.length),first=n;
      nav.querySelector('button')?.remove();
      for(;n<stop;n++){
        const i=matches[n],a=link(i);
        if(i===current)a.setAttribute('aria-current','page');
        nav.append(a);
      }
      if(n<matches.length){
        const b=make('button','Show more'); b.onclick=more; nav.append(b);
      }
      if(first)nav.children[first].focus();
    }
    more();nav.scrollTop=0;
  }
  function references(label,ids){
    const known=ids.filter(i=>typeof i==='number').sort((a,b)=>a-b);
    const other=ids.filter(i=>typeof i==='string'&&!symbols.has(i)).sort();
    const declarations=ids.filter(i=>typeof i==='string'&&symbols.has(i)).sort();
    if(!ids.length)return;
    const panel=make('details');panel.open=known.length>0&&known.length<=12;
    panel.append(make('summary',label+' · '+fmt(ids.length)));
    if(known.length){
      const ul=make('ul');
      for(const i of known){
        const li=make('li');li.append(link(i),make('small',rows[i].kind));ul.append(li);
      }
      panel.append(ul);
    }
    if(declarations.length){
      const ul=make('ul');
      for(const name of declarations){
        const li=make('li');li.append(definition(name,name),make('small',symbols.get(name).kind));ul.append(li);
      }
      panel.append(ul);
    }
    if(other.length){
      const more=make('details'),ul=make('ul');
      more.append(make('summary','Other constants · '+fmt(other.length)));
      other.forEach(name=>ul.append(make('li',name)));
      more.append(ul);more.open=!known.length;panel.append(more);
    }
    $('#refs').append(panel);
  }
  function show(){
    let name;
    try{name=decodeURIComponent(location.hash.slice(1))}catch{}
    $('#message').textContent=location.hash&&!names.has(name)?'Unknown theorem. Showing the starting theorem.':'';
    current=names.get(name)??names.get(main);
    const r=rows[current];
    document.title=r.name+' · AREST';
    $('#kind').textContent=r.kind+' theorem';
    $('h1').textContent=r.name;
    $('#full').href=base+'/'+r.kind+'/'+r.file;
    $('#facts').textContent=fmt(r.facts)+' proof facts';
    words($('#text'),r);
    claims($('#claims'),r.statement.map(key=>symbols.get(key)),true);
    $('#notice').textContent='';
    $('#refs').replaceChildren(make('h2','Direct references'));
    references('In the statement',r.statement);
    references('In the proof',r.proof);
    references('Referenced by',[...incoming[current]]);
    if(!r.statement.length&&!r.proof.length&&!incoming[current].size)$('#refs').append(make('p','None recorded.'));
    $('article').hidden=false;
    $('#list').querySelectorAll('a').forEach(a=>{
      if(a.textContent===r.name)a.setAttribute('aria-current','page');
      else a.removeAttribute('aria-current');
    });
    if(compact.matches)$('#browse').open=false;
    window.scrollTo(0,0);
  }
  $('#copy').onclick=async()=>{
    const text=$('#text');
    try{await navigator.clipboard.writeText(text.textContent);$('#notice').textContent='Copied.'}
    catch{getSelection().selectAllChildren(text);$('#notice').textContent='Statement selected. Use Copy.'}
  };
  $('#query').oninput=$('#filter').onchange=results;
  compact.onchange=()=>{$('#browse').open=!compact.matches};
  window.onhashchange=()=>{show();$('h1').focus({preventScroll:true})};
  show();results();
}
start().catch(e=>{
  $('#count').textContent='Index unavailable';
  $('#message').textContent='Use a browser with gzip stream support, or open the theorem indexes below.';
  console.error(e);
});
</script>
</html>"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    src, dest = args.directory.resolve(), args.output.resolve()
    if dest.suffix.lower() != ".html":
        parser.error("Expected an .html destination")
    rows = collect(src)
    base = quote(Path(os.path.relpath(src, dest.parent)).as_posix())
    definitions = src / "definitions.json"
    glossary = json.loads(definitions.read_text(encoding="utf-8")) if definitions.exists() else []
    # Some generated definitions expand to millions of characters. Keep
    # these inside the offline file, but decompress only when requested.
    for symbol in glossary:
        if len(symbol["value"] or "") > 65536:
            value = symbol.pop("value").encode()
            symbol["compressed"] = base64.b64encode(gzip.compress(value, compresslevel=6, mtime=0)).decode("ascii")
    checked = src / "relations.json"
    relations = json.loads(checked.read_text(encoding="utf-8")) if checked.exists() else []
    data = json.dumps([base, rows, glossary, relations], ensure_ascii=False, separators=(",", ":")).encode()
    payload = base64.b64encode(gzip.compress(data, compresslevel=6, mtime=0)).decode("ascii")
    page = PAGE.replace("__DATA__", payload).replace("__DIR__", base)
    if not (src / "generated").is_dir():
        page = page.replace(f'<a href="{base}/generated/index.tsv">Generated index</a>', '')
    dest.write_text(page, encoding="utf-8")
    print(f"{len(rows):,} complete statements in {dest} ({dest.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
