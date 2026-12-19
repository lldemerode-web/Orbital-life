// Orbital Life 0.1.3 — free root movement, drag placement, flush parachute.
const $=id=>document.getElementById(id);
const G=9.81, BUDGET=5000000, FLOOR=.12;
const catalog=[
 {id:'pod',name:'OL-1 Command Pod',h:1.4,r:.85,dry:900,cost:1800},
 {id:'chute',name:'Recovery Parachute',h:.35,r:.36,dry:80,cost:400},
 {id:'tank',name:'FT-200 Fuel Tank',h:2,r:.85,dry:300,fuel:1800,cost:800,radial:true},
 {id:'large',name:'FT-800 Fuel Tank',h:4,r:.85,dry:650,fuel:5400,cost:1900,radial:true},
 {id:'engine',name:'Vanguard Liquid Engine',h:1.1,r:.8,dry:450,thrust:180000,isp:310,cost:2200},
 {id:'vac',name:'Horizon Vacuum Engine',h:1.3,r:.8,dry:300,thrust:65000,isp:345,cost:2600},
 {id:'sep',name:'Stack Decoupler',h:.25,r:.85,dry:90,cost:300}
];
const lookup=id=>catalog.find(p=>p.id===id), fmt=n=>Math.round(n).toLocaleString();
const OPP={top:'bottom',bottom:'top',east:'west',west:'east',north:'south',south:'north'};
const RADIAL=['east','west','north','south'];
const axial=['top','bottom'];
let THREE,OrbitControls,scene,camera,renderer,controls,rocket,ghost,raycaster;
let nodes=[],assemblyAnchor=null,mode='Sandbox',held=null,history=[],uidCounter=0,meshes=[],points=[],target=null;
let pending=null, cursor=null, positions=new Map(), visibleNodes=[], needFit=false, overlayNodes=[];
const freshId=()=> 'p'+(++uidCounter);
const clone=a=>a.map(x=>({...x}));
const V=(x=0,y=0,z=0)=>new THREE.Vector3(x,y,z);
const shape=n=>lookup(n.id);
function ports(n){return shape(n).radial?[...axial,...RADIAL]:axial}
function offset(n,port){
 const p=shape(n);
 if(port==='top')return V(0,p.h/2,0);
 if(port==='bottom')return V(0,-p.h/2,0);
 if(port==='east')return V(p.r+.025,0,0);
 if(port==='west')return V(-p.r-.025,0,0);
 if(port==='north')return V(0,0,p.r+.025);
 if(port==='south')return V(0,0,-p.r-.025);
 return V();
}
function subtree(id,list=nodes){
 const ids=new Set([id]);let changed=true;
 while(changed){changed=false;for(const n of list)if(ids.has(n.parent)&&!ids.has(n.uid)){ids.add(n.uid);changed=true}}
 return ids;
}
function calcPositions(list,ground=true,rootCenter=V()){
 const out=new Map(), index=new Map(list.map(n=>[n.uid,n]));
 const place=(n,trail=new Set())=>{
  if(out.has(n.uid))return out.get(n.uid);
  if(trail.has(n.uid))throw Error('Invalid circular assembly');
  trail.add(n.uid);
  const parent=index.get(n.parent);
  const v=parent?place(parent,trail).clone().add(offset(parent,n.port)).sub(offset(n,n.selfPort)):rootCenter.clone();
  out.set(n.uid,v);return v;
 };
 for(const n of list)place(n);
 if(ground&&list.length){
  const low=Math.min(...list.map(n=>out.get(n.uid).y-shape(n).h/2));
  for(const v of out.values())v.y+=FLOOR-low;
 }
 return out;
}
// The root position persists independently of the camera and of the rocket's layout.
function assemblyPositions(list=nodes){
 return assemblyAnchor?calcPositions(list,false,V(...assemblyAnchor)):calcPositions(list);
}
function anchorCurrent(){
 if(!assemblyAnchor&&nodes.length){
  const root=nodes.find(n=>n.parent==null);
  if(root)assemblyAnchor=assemblyPositions().get(root.uid).toArray();
 }
}
function keepAboveFloor(){
 if(!nodes.length){assemblyAnchor=null;return}
 anchorCurrent();
 const ps=assemblyPositions();
 const low=Math.min(...nodes.map(n=>ps.get(n.uid).y-shape(n).h/2));
 if(low<FLOOR)assemblyAnchor[1]+=FLOOR-low;
}
function occupied(n,port,list){
 return (n.parent!=null&&n.selfPort===port&&list.some(p=>p.uid===n.parent))||
   list.some(c=>c.parent===n.uid&&c.port===port);
}
function openPoints(){
 if(!held)return [];
 const movingRoot=held.items[0], allowed=ports(movingRoot), out=[];
 for(const n of visibleNodes)for(const port of ports(n)){
  const self=OPP[port];
  if(!allowed.includes(self)||occupied(n,port,visibleNodes)||occupied(movingRoot,self,held.items))continue;
  out.push({uid:n.uid,port,self,pos:positions.get(n.uid).clone().add(offset(n,port)),radial:RADIAL.includes(port)});
 }
 return out;
}
function overlaps(center){
 if(!held||!visibleNodes.length)return false;
 const rel=held.rel;
 for(const a of held.items){
  const pa=shape(a),av=rel.get(a.uid).clone().add(center);
  for(const b of visibleNodes){
   const pb=shape(b),bv=positions.get(b.uid);
   const vertical=Math.abs(av.y-bv.y)<(pa.h+pb.h)/2-.025;
   const horizontal=Math.hypot(av.x-bv.x,av.z-bv.z)<pa.r+pb.r-.025;
   if(vertical&&horizontal)return true;
  }
 }
 return false;
}
function snapCenter(p){return p.pos.clone().sub(offset(held.items[0],p.self))}
function disposeGroup(group){
 group.traverse(o=>{if(o.isMesh){o.geometry.dispose();if(Array.isArray(o.material))o.material.forEach(m=>m.dispose());else o.material.dispose()}});
 group.clear();
}
function material(color,roughness=.42,metalness=.55){
 return new THREE.MeshStandardMaterial({color,roughness,metalness});
}
function makePart(n,preview=false){
 const p=shape(n),group=new THREE.Group();
 const metal=material(0xc9d3da), dark=material(0x303b43,.38,.78), trim=material(0x718594,.32,.72),white=material(0xe7e8df,.54,.25), glass=material(0x143d55,.21,.45);
 const used=new Set(); 
 function cyl(rt,rb,h,y,mat,seg=48){
  const m=new THREE.Mesh(new THREE.CylinderGeometry(rt,rb,h,seg),mat);
  m.position.y=y;m.userData.uid=n.uid;group.add(m);used.add(mat);if(!preview)meshes.push(m);return m;
 }
 function ring(r,y,mat,h=.06){cyl(r,r,h,y,mat)}
 if(p.id==='pod'){
  cyl(.35,p.r,p.h,0,metal);ring(.36,p.h/2-.045,dark,.09);ring(p.r,-p.h/2+.045,trim,.09);
  const win=new THREE.Mesh(new THREE.BoxGeometry(.43,.28,.06),glass);
  win.position.set(0,.18,.61);win.rotation.x=-.32;win.userData.uid=n.uid;group.add(win);used.add(glass);if(!preview)meshes.push(win);
 }else if(p.thrust){
  cyl(.48,.48,p.h*.24,p.h*.38,metal);
  cyl(.35,p.r,p.h*.73,-p.h*.13,dark);
  ring(p.r,-p.h/2+.035,trim,.07);
  for(let k=0;k<8;k++){
   const rib=new THREE.Mesh(new THREE.BoxGeometry(.05,p.h*.45,.05),trim);
   const a=k*Math.PI/4;rib.position.set(Math.cos(a)*.51,-.1,Math.sin(a)*.51);
   rib.rotation.z=Math.sin(a)*.20;rib.userData.uid=n.uid;group.add(rib);used.add(trim);if(!preview)meshes.push(rib);
  }
 }else if(p.id==='sep'){
  cyl(p.r,p.r,p.h,0,dark);ring(p.r+.025,.045,trim,.07);ring(p.r+.025,-.045,trim,.07);
 }else if(p.id==='chute'){
  // The capsule's upper rim is .36 m: the parachute's flange matches it exactly.
  cyl(.19,p.r,p.h,0,white);ring(p.r,-p.h/2+.03,dark,.06);
 }else{
  cyl(p.r,p.r,p.h,0,white);ring(p.r+.016,p.h/2-.08,trim,.12);ring(p.r+.016,-p.h/2+.08,trim,.12);
  if(p.h>3)ring(p.r+.01,0,trim,.055);
 }
 if(preview)for(const m of used){m.transparent=true;m.opacity=.6;m.depthWrite=false;m.emissive.setHex(0x1b4639);m.emissiveIntensity=.5}
 for(const m of [metal,dark,trim,white,glass])if(!used.has(m))m.dispose();
 return group;
}
function buildScene(){
 scene=new THREE.Scene();scene.background=new THREE.Color(0x283b48);scene.fog=new THREE.Fog(0x283b48,50,130);
 camera=new THREE.PerspectiveCamera(42,1,.08,400);camera.position.set(7,5.5,10);
 renderer=new THREE.WebGLRenderer({antialias:true,powerPreference:'high-performance'});renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,2));
 renderer.domElement.setAttribute('aria-label','3D rocket assembly hangar');renderer.domElement.setAttribute('tabindex','0');$('view').prepend(renderer.domElement);
 controls=new OrbitControls(camera,renderer.domElement);controls.enableDamping=true;controls.target.set(0,1.9,0);
 controls.mouseButtons.RIGHT=THREE.MOUSE.ROTATE;controls.minDistance=2.2;controls.maxDistance=145;controls.maxPolarAngle=Math.PI*.48;controls.panSpeed=.7;
 scene.add(new THREE.HemisphereLight(0xe4f2ff,0x53616b,2.2));
 const light=new THREE.DirectionalLight(0xfff5dd,3.2);light.position.set(7,13,8);scene.add(light);
 const fill=new THREE.DirectionalLight(0x93c3ed,1.2);fill.position.set(-6,6,-8);scene.add(fill);
 scene.add(new THREE.GridHelper(60,60,0x788d9a,0x405463));
 const floor=new THREE.Mesh(new THREE.PlaneGeometry(60,60),material(0x35454f,.88,.05));floor.rotation.x=-Math.PI/2;floor.position.y=-.025;scene.add(floor);
 for(const x of [-10,10])for(const z of [-10,10]){
  const beam=new THREE.Mesh(new THREE.BoxGeometry(.45,20,.45),material(0x586b78,.7,.45));
  beam.position.set(x,10,z);scene.add(beam);
 }
 // A hangar launch stand and pale construction axis.
 const stand=new THREE.Mesh(new THREE.CylinderGeometry(1.6,1.7,.1,64),material(0x54626e,.7,.4));stand.position.y=.015;scene.add(stand);
 const guide=new THREE.Mesh(new THREE.TorusGeometry(1.32,.025,8,64),material(0xa9bfca,.6,.2));guide.rotation.x=Math.PI/2;guide.position.y=.075;scene.add(guide);
 rocket=new THREE.Group();ghost=new THREE.Group();scene.add(rocket,ghost);ghost.visible=false;raycaster=new THREE.Raycaster();
 if(window.ResizeObserver)new ResizeObserver(resize).observe($('view'));else window.addEventListener('resize',resize);
 bindPointer();
 renderer.setAnimationLoop(()=>{
  if($('editor').hidden)return;
  controls.update();camera.updateMatrixWorld();
  if(held){updatePreview();drawNodes()}
  renderer.render(scene,camera);
 });
}
function resize(){
 if(!renderer)return;const w=$('view').clientWidth,h=$('view').clientHeight;
 if(w<1||h<1)return;renderer.setSize(w,h,false);camera.aspect=w/h;camera.updateProjectionMatrix();
 if(needFit){needFit=false;fit()}
}
function fit(){
 if(!camera)return;
 const ps=assemblyPositions();
 let center=V(0,1.6,0),h=3.2,w=2.4;
 if(nodes.length){
  const lo=V(Infinity,Infinity,Infinity),hi=V(-Infinity,-Infinity,-Infinity);
  for(const n of nodes){
   const v=ps.get(n.uid),p=shape(n);
   lo.min(v.clone().sub(V(p.r,p.h/2,p.r)));
   hi.max(v.clone().add(V(p.r,p.h/2,p.r)));
  }
  center=lo.clone().add(hi).multiplyScalar(.5);
  h=hi.y-lo.y;w=Math.max(hi.x-lo.x,hi.z-lo.z);
 }
 const half=Math.max(h*.55,w*.65/Math.max(.5,camera.aspect),2);
 const distance=Math.max(7.8,half/Math.tan(THREE.MathUtils.degToRad(camera.fov/2))*1.4);
 const dir=camera.position.clone().sub(controls.target).normalize();
 controls.target.copy(center);camera.position.copy(center).addScaledVector(dir,distance);
 controls.update();camera.updateMatrixWorld();
}
function rect(){return renderer.domElement.getBoundingClientRect()}
function isInView(x,y){const r=rect();return x>=r.left&&x<=r.right&&y>=r.top&&y<=r.bottom}
function screen(v){
 const r=rect(),p=v.clone().project(camera);
 if(p.z>1||p.z<-1)return null;
 return {x:(p.x*.5+.5)*r.width,y:(.5-p.y*.5)*r.height};
}
function rayAt(x,y){
 const r=rect();raycaster.setFromCamera(new THREE.Vector2((x-r.left)/r.width*2-1,1-(y-r.top)/r.height*2),camera);return raycaster;
}
function pick(x,y){
 rocket.updateMatrixWorld(true);const hit=rayAt(x,y).intersectObjects(meshes,false)[0];
 return hit?{uid:hit.object.userData.uid,point:hit.point.clone()}:null;
}
function setCursor(x,y){cursor=isInView(x,y)?{x,y}:null}
function previewMaterial(valid){
 ghost.traverse(o=>{if(o.isMesh){o.material.emissive.setHex(valid?0x1e753f:0x81302e);o.material.emissiveIntensity=.65;o.material.opacity=valid?.72:.44}});
}
// Intersect a vertical plane through the original grab point. This keeps the
// piece under the pointer instead of pinning it to the launch stand.
function freePosition(){
 if(!cursor)return null;
 const normal=camera.getWorldDirection(V());normal.y=0;
 if(normal.lengthSq()<.001)normal.set(0,0,1);else normal.normalize();
 const plane=new THREE.Plane().setFromNormalAndCoplanarPoint(normal,held.planePoint);
 const hit=rayAt(cursor.x,cursor.y).ray.intersectPlane(plane,V());
 return hit?hit.sub(held.grabOffset):null;
}
function floorClamp(center){
 const low=Math.min(...held.items.map(n=>held.rel.get(n.uid).y-shape(n).h/2));
 center.y=Math.max(center.y,FLOOR-low);
 return center;
}
function updatePreview(){
 if(!held)return;
 target=null;
 const first=!visibleNodes.length,free=freePosition();
 if(first){
  // Root placement is free in the construction plane, not locked to (0,0,0).
  const center=floorClamp(free||held.initialCenter.clone());
  ghost.position.copy(center);ghost.visible=true;previewMaterial(true);
  target={root:true,valid:true,center:center.clone()};return;
 }
 // Match either the cursor aimed at a node or the held part's own
 // attachment point as it approaches another attachment point.
 let best=null,bestD=Infinity;
 if(cursor&&free){
  const r=rect(),x=cursor.x-r.left,y=cursor.y-r.top;
  for(const p of points){
   const s=screen(p.pos);if(!s)continue;
   const moving=screen(free.clone().add(offset(held.items[0],p.self)));
   const pointerD=Math.hypot(s.x-x,s.y-y);
   const portD=moving?Math.hypot(s.x-moving.x,s.y-moving.y):Infinity;
   const d=Math.min(pointerD,portD+5);
   if(d<bestD){bestD=d;best=p}
  }
 }
 const tolerance=window.matchMedia('(pointer:coarse)').matches?45:32;
 if(best&&bestD<=tolerance){
  const center=snapCenter(best),valid=!overlaps(center);
  target={...best,valid};ghost.position.copy(center);ghost.visible=true;previewMaterial(valid);return;
 }
 ghost.visible=Boolean(free);
 if(free){
  ghost.position.copy(free);
  // A neutral translucent preview remains easy to see when not snapped.
  ghost.traverse(o=>{if(o.isMesh){o.material.emissive.setHex(0x315874);o.material.emissiveIntensity=.35;o.material.opacity=.7}});
 }
}
function resetOverlay(){
 const overlay=$('snap-overlay');overlay.replaceChildren();overlayNodes=[];
 if(!held)return;
 const draw=visibleNodes.length?points:[];
 for(const p of draw){
  const el=document.createElement('i');el.className='node';
  if(p.port){el.dataset.port=p.port;el.dataset.uid=p.uid}
  overlay.append(el);overlayNodes.push({p,el});
 }
}
function drawNodes(){
 for(const {p,el} of overlayNodes){
  const s=screen(p.pos);
  el.hidden=!s;if(!s)continue;
  const active=p.root||(target&&target.uid===p.uid&&target.port===p.port);
  el.className='node'+(p.radial?' radial':'')+(active?' target':'')+(active&&!p.root&&!target.valid?' invalid':'');
  el.style.left=s.x+'px';el.style.top=s.y+'px';
 }
}
function rebuild(){
 if(!rocket)return;
 disposeGroup(rocket);disposeGroup(ghost);meshes=[];
 const omitted=held?.moving?new Set(held.items.map(n=>n.uid)):new Set();
 visibleNodes=nodes.filter(n=>!omitted.has(n.uid));
 // Keep the original assembly's coordinates during a move to avoid shifting attachment points.
 positions=assemblyPositions();
 for(const n of visibleNodes){const model=makePart(n);model.position.copy(positions.get(n.uid));rocket.add(model)}
 if(held){
  held.rel=calcPositions(held.items,false);
  for(const n of held.items){const model=makePart(n,true);model.position.copy(held.rel.get(n.uid));ghost.add(model)}
  ghost.visible=true;
 }else{ghost.visible=false;cursor=null;$('snap-overlay').replaceChildren()}
 points=openPoints();target=null;resetOverlay();
 updatePanel();
 if(held){updatePreview();drawNodes()}
}
function notice(t){$('notice').textContent=t}
function snapshot(){history.push({nodes:clone(nodes),anchor:assemblyAnchor?.slice()||null});if(history.length>30)history.shift()}
function takeNew(id){
 const p=lookup(id);if(!p)return;
 if(mode==='Career'&&costOf(nodes)+p.cost>BUDGET){notice('Budget exceeded.');return}
 if(held)cancel(false);
 const n={uid:freshId(),id,parent:null,port:null,selfPort:null};
 held={moving:false,items:[n],initialCenter:controls.target.clone(),planePoint:controls.target.clone(),grabOffset:V()};controls.enableRotate=true;controls.enablePan=false;rebuild();
 notice(nodes.length?'Drag the part near a green attachment point, then release.':'Drag the first part anywhere in the hangar, then release.');
}
function takeExisting(uid,grabPoint=null){
 const orig=nodes.find(n=>n.uid===uid);if(!orig)return;
 if(held)cancel(false);
 const ids=subtree(uid);
 const root={...orig,parent:null,port:null,selfPort:null};
 const center=assemblyPositions().get(uid).clone();
 const grab=grabPoint?grabPoint.clone():center.clone();
 held={moving:true,items:[root,...clone(nodes.filter(n=>ids.has(n.uid)&&n.uid!==uid))],initialCenter:center,planePoint:grab.clone(),grabOffset:grab.sub(center)};
 controls.enableRotate=true;controls.enablePan=false;rebuild();
 notice('Section detached for placement. Its connected parts move with it.');
}
function cancel(show=true){
 if(!held)return;held=null;controls.enableRotate=true;controls.enablePan=true;rebuild();if(show)notice('Placement canceled.');
}
function place(x,y){
 if(!held||!isInView(x,y))return false;
 setCursor(x,y);camera.updateMatrixWorld();updatePreview();
 if(!target||!target.valid){notice('No valid snap point here. Move to a green circle or diamond.');return false}
 const item=held.items[0],rootTarget=target.root;
 snapshot();
 if(rootTarget)assemblyAnchor=target.center.toArray();else anchorCurrent();
 if(held.moving){const moving=new Set(held.items.map(n=>n.uid));nodes=nodes.filter(n=>!moving.has(n.uid))}
 nodes.push({...item,parent:rootTarget?null:target.uid,port:rootTarget?null:target.port,selfPort:rootTarget?null:target.self},...held.items.slice(1));
 const title=shape(item).name;
 keepAboveFloor();
 held=null;controls.enableRotate=true;controls.enablePan=true;rebuild();
 // Do not recenter the camera after a deliberate root move.
 if(!rootTarget)ensureVisible();
 notice(title+' attached.');return true;
}
function ensureVisible(){
 const pos=assemblyPositions();
 for(const n of nodes){
  const v=pos.get(n.uid),p=shape(n);
  if([v.clone().add(V(0,p.h/2,0)),v.clone().sub(V(0,p.h/2,0))].some(q=>{const s=q.project(camera);return Math.abs(s.x)>.86||Math.abs(s.y)>.86||s.z>1})){fit();break}
 }
}
function removeHeld(){
 if(!held)return;
 if(held.moving){snapshot();const ids=new Set(held.items.map(n=>n.uid));nodes=nodes.filter(n=>!ids.has(n.uid));if(!nodes.length)assemblyAnchor=null}
 cancel(false);notice('Held part or section removed.');
}
function undo(){
 if(!history.length)return;if(held)cancel(false);
 const previous=history.pop();nodes=previous.nodes;assemblyAnchor=previous.anchor;rebuild();fit();notice('Previous assembly restored.');
}
function costOf(list){return list.reduce((s,n)=>s+shape(n).cost,0)}
function metrics(){
 const pos=calcPositions(nodes), sorted=[...nodes].sort((a,b)=>pos.get(a.uid).y-pos.get(b.uid).y);
 // For the original inline stack, each decoupler separates the stages above and below it.
 // Side-mounted tanks are grouped by their center height. Fuel flow is an ideal estimate.
 const cuts=sorted.filter(n=>n.id==='sep').map(n=>pos.get(n.uid).y);
 const stageOf=n=>1+cuts.filter(y=>y<pos.get(n.uid).y-.0001).length;
 const mass=nodes.reduce((s,n)=>s+shape(n).dry+(shape(n).fuel||0),0);
 const fuel=nodes.reduce((s,n)=>s+(shape(n).fuel||0),0);
 const first=nodes.filter(n=>stageOf(n)===1).map(shape);
 const thrust=first.reduce((s,p)=>s+(p.thrust||0),0);
 let rem=mass,dv=0;
 for(let i=1;i<=cuts.length+1;i++){
  const ps=nodes.filter(n=>stageOf(n)===i).map(shape),f=ps.reduce((a,p)=>a+(p.fuel||0),0),eng=ps.filter(p=>p.thrust),t=eng.reduce((a,p)=>a+p.thrust,0),flow=eng.reduce((a,p)=>a+p.thrust/(p.isp*G),0);
  if(f&&t&&rem>f)dv+=t/flow*Math.log(rem/(rem-f));
  rem-=ps.reduce((a,p)=>a+p.dry+(p.fuel||0),0);
 }
 const h=nodes.length?Math.max(...nodes.map(n=>pos.get(n.uid).y+shape(n).h/2))-FLOOR:0;
 return {mass,fuel,thrust,dv,h,first,stageOf,sorted,cost:costOf(nodes)};
}
function updatePanel(){
 const m=metrics(),rows=[['Mass',fmt(m.mass)+' kg'],['Fuel',fmt(m.fuel)+' kg'],['Height',m.h.toFixed(2)+' m'],['Stage 1 thrust',fmt(m.thrust/1000)+' kN'],['Initial TWR',m.mass?(m.thrust/(m.mass*G)).toFixed(2):'0.00'],['Ideal Δv',fmt(m.dv)+' m/s'],['Cost',fmt(m.cost)+' cr']];
 if(mode==='Career')rows.push(['Budget remaining',fmt(BUDGET-m.cost)+' cr']);
 $('stats').replaceChildren(...rows.map(([label,value])=>{const row=document.createElement('div');row.className='statline';const span=document.createElement('span');span.textContent=label;const b=document.createElement('strong');b.textContent=value;row.append(span,b);return row}));
 if(nodes.some(n=>RADIAL.includes(n.port))){const p=document.createElement('p');p.className='subtext';p.textContent='Stage and fuel estimates for side-mounted tanks are simplified.';$('stats').append(p)}
 $('stack').replaceChildren();
 for(const n of [...m.sorted].reverse()){
  const b=document.createElement('button');b.textContent='S'+m.stageOf(n)+' · '+shape(n).name;
  if(held?.items.some(p=>p.uid===n.uid))b.classList.add('held');
  b.style.touchAction='none';
  // The staging list is also a drag handle. Capture on its stable parent,
  // because rebuilding the list replaces the individual button.
  b.addEventListener('pointerdown',e=>{
   if(e.button!==0||e.isPrimary===false)return;
   setCursor(e.clientX,e.clientY);
   if(!held?.moving||held.items[0].uid!==n.uid)takeExisting(n.uid);
   pending={kind:'palette',id:e.pointerId,x:e.clientX,y:e.clientY,dragged:false};
   capturePointer($('stack'),e);e.preventDefault();
  });
  b.onclick=e=>{if(e.detail===0){if(held?.items.some(p=>p.uid===n.uid))cancel();else takeExisting(n.uid)}};
  $('stack').append(b)
 }
 for(const b of $('parts').querySelectorAll('button'))b.classList.toggle('active',held&&!held.moving&&held.items[0].id===b.dataset.part);
 $('held-label').textContent=held?'Holding: '+shape(held.items[0]).name+(held.items.length>1?' + '+(held.items.length-1)+' parts':''):'No part held';
 $('cancel').disabled=!held;$('remove').disabled=!held;$('undo').disabled=!history.length;
 $('clear').disabled=!nodes.length&&!held;
 $('hint').textContent=held?(visibleNodes.length?'Drag toward a green snap point, then release • circles = stack, diamonds = side':'Drag the first part anywhere above the floor, then release'):(nodes.length?'Drag a part to move its section • drag empty space to orbit • scroll or pinch to zoom':'Choose a part to begin building.');
 document.body.classList.toggle('holding',Boolean(held));
}
function capturePointer(el,e){
 try{el.setPointerCapture(e.pointerId)}catch{}
}
function bindPointer(){
 const canvas=renderer.domElement;
 // Intercept primary-button presses on parts before OrbitControls can orbit.
 canvas.addEventListener('pointerdown',e=>{
  if(e.button!==0||e.isPrimary===false)return;
  if(held){
   pending={kind:'place',id:e.pointerId};setCursor(e.clientX,e.clientY);
   capturePointer(canvas,e);
   e.preventDefault();e.stopImmediatePropagation();return;
  }
  const hit=pick(e.clientX,e.clientY);
  if(hit){
   pending={kind:'existing',uid:hit.uid,point:hit.point,id:e.pointerId};
   setCursor(e.clientX,e.clientY);takeExisting(hit.uid,hit.point);
   capturePointer(canvas,e);
   e.preventDefault();e.stopImmediatePropagation();
   pending.x=e.clientX;pending.y=e.clientY;pending.dragged=false;
  }
 },true);
 canvas.addEventListener('contextmenu',e=>e.preventDefault());
 window.addEventListener('pointermove',e=>{
  if(e.isPrimary===false)return;
  if(pending&&pending.id===e.pointerId){
   if((pending.kind==='existing'||pending.kind==='palette')&&Math.hypot(e.clientX-pending.x,e.clientY-pending.y)>4)pending.dragged=true;
  }
  if(held){setCursor(e.clientX,e.clientY);updatePreview();drawNodes()}
 },true);
 window.addEventListener('pointerup',e=>{
  if(!pending||pending.id!==e.pointerId)return;
  const p=pending;pending=null;
  // A quick tap picks the part up. A drag places it at the release position.
  if((p.kind==='place'||p.dragged)&&isInView(e.clientX,e.clientY))place(e.clientX,e.clientY);
 },true);
 window.addEventListener('pointercancel',e=>{if(pending?.id===e.pointerId)pending=null},true);
 window.addEventListener('blur',()=>{pending=null});
}
function open(m){
 mode=m==='Career'?'Career':'Sandbox';$('mode').textContent=mode.toUpperCase();$('menu').hidden=true;$('editor').hidden=false;
 try{if(!renderer)buildScene();resize();rebuild();fit();notice('Pick a part from the library.')}
 catch(err){console.error(err);$('editor').hidden=true;$('menu').hidden=false;$('loading').textContent='3D graphics could not start. Enable WebGL / hardware acceleration and reload.'}
}
function validateSave(s){
 if(!s||typeof s!=='object')throw Error('Invalid save');
 if(Array.isArray(s.nodes)){
  const a=s.nodes, ids=new Set(a.map(n=>n.uid));
  if(a.length!==ids.size||a.some(n=>!lookup(n.id)||typeof n.uid!=='string'||(n.parent!=null&&(!ids.has(n.parent)||!OPP[n.port]||OPP[n.port]!==n.selfPort))))throw Error('Invalid assembly');
  if(a.length&&a.filter(n=>n.parent==null).length!==1)throw Error('Missing root');
  calcPositions(a);
  for(const n of a){const count=Number(n.uid.replace(/^p/,''));if(Number.isFinite(count))uidCounter=Math.max(uidCounter,count)}
  return clone(a);
 }
 // Migrate original 0.1 saves: top-to-bottom part IDs.
 if(Array.isArray(s.parts)){
  const a=[];for(const id of s.parts.filter(lookup)){
   a.push({uid:freshId(),id,parent:a.length?a[a.length-1].uid:null,port:a.length?'bottom':null,selfPort:a.length?'top':null})
  }return a;
 }
 throw Error('Invalid save');
}
function bindUI(){
 for(const p of catalog){
  const b=document.createElement('button');b.type='button';b.dataset.part=p.id;b.textContent=p.name;
  const s=document.createElement('small');s.textContent=fmt(p.dry)+' kg dry · '+fmt(p.cost)+' cr';b.append(s);
  b.addEventListener('pointerdown',e=>{
   if(e.button!==0||e.isPrimary===false||!renderer)return;
   takeNew(p.id);pending={kind:'palette',id:e.pointerId,x:e.clientX,y:e.clientY,dragged:false};
   capturePointer(b,e);e.preventDefault();b.focus({preventScroll:true});
  });
  // Keyboard activation and accessibility tools still work.
  b.addEventListener('click',e=>{if(e.detail===0)takeNew(p.id)});
  $('parts').append(b);
 }
 document.querySelectorAll('[data-mode]').forEach(b=>b.onclick=()=>{
  if(held)cancel(false);nodes=[];assemblyAnchor=null;history=[];$('name').value='Untitled vehicle';open(b.dataset.mode);
 });
 $('home').onclick=()=>{if(held)cancel(false);$('editor').hidden=true;$('menu').hidden=false};
 $('cancel').onclick=()=>cancel();$('remove').onclick=removeHeld;$('undo').onclick=undo;$('fit').onclick=fit;
 $('clear').onclick=()=>{if(nodes.length)snapshot();if(held)cancel(false);nodes=[];assemblyAnchor=null;rebuild();fit();notice('Assembly cleared.')};
 $('save').onclick=()=>{try{
  localStorage.setItem('orbital-life-v01',JSON.stringify({version:3,nodes,anchor:assemblyAnchor,mode,name:$('name').value}));notice('Vehicle saved on this device.');
 }catch{notice('Local storage unavailable.')}};
 $('resume').onclick=()=>{try{
  if(held)cancel(false);const s=JSON.parse(localStorage.getItem('orbital-life-v01'));nodes=validateSave(s);assemblyAnchor=Array.isArray(s.anchor)&&s.anchor.length===3&&s.anchor.every(Number.isFinite)?s.anchor.slice():null;keepAboveFloor();history=[];$('name').value=String(s.name||'Untitled vehicle');open(s.mode);
 }catch{alert('No valid saved vehicle.')}};
 $('launch').onclick=()=>{
  if(held){notice('Place or cancel the held section before checking readiness.');return}
  const m=metrics();notice(!nodes.some(n=>n.id==='pod')?'Add a command pod.':!m.first.some(p=>p.fuel)?'Add fuel to the first stage.':m.thrust<=m.mass*G?'Initial thrust is too low for liftoff.':'Vehicle passes basic readiness checks. Flight simulation is not yet included.');
 };
 window.addEventListener('keydown',e=>{if($('editor').hidden||e.target instanceof HTMLInputElement)return;
  if(e.key==='Escape')cancel();
  if(e.key==='Delete'&&held){e.preventDefault();removeHeld()}
  if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='z'){e.preventDefault();undo()}
 });
}
(async()=>{
 const buttons=[...document.querySelectorAll('[data-mode]'),$('resume')];buttons.forEach(b=>b.disabled=true);
 try{
  [THREE,{OrbitControls}]=await Promise.all([import('three'),import('three/addons/controls/OrbitControls.js')]);
  bindUI();buttons.forEach(b=>b.disabled=false);$('loading').textContent='';
 }catch(err){console.error(err);$('loading').textContent='3D library could not load. Check your internet connection and reload.'}
})();
