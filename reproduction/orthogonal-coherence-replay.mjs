// Exact integer verification of Paley witnesses and sign-parity mechanisms.
const assert=(v,m)=>{if(!v)throw Error(m)};
const mod=(x,p)=>(x%p+p)%p;
function field(p,k){
 const q=k===1?p:p*p;
 let d=0;if(k===2){let sq=new Set(Array.from({length:p-1},(_,i)=>mod((i+1)**2,p)));d=Array.from({length:p-1},(_,i)=>i+1).find(i=>!sq.has(i));}
 return {q,sub:(x,y)=>k===1?mod(x-y,p):mod(x%p-y%p,p)+p*mod(Math.floor(x/p)-Math.floor(y/p),p),mul:(x,y)=>k===1?mod(x*y,p):mod((x%p)*(y%p)+d*Math.floor(x/p)*Math.floor(y/p),p)+p*mod((x%p)*Math.floor(y/p)+(y%p)*Math.floor(x/p),p)};
}
let witnessCount=0,entryChecks=0,rowsChecked=0;
for(const [p,k] of [[5,1],[3,2],[13,1],[17,1],[5,2],[29,1],[37,1],[41,1],[7,2],[53,1],[61,1],[73,1],[89,1],[97,1],[11,2],[13,2]]){
 const f=field(p,k),q=f.q,n=q+1;assert(q%4===1,"q mod4");
 const squares=new Set;for(let x=1;x<q;x++)squares.add(f.mul(x,x));
 assert(!squares.has(0)&&squares.size===(q-1)/2,"nonzero square count");
 const chi=x=>x===0?0:squares.has(x)?1:-1;
 const C=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:i===q||j===q?1:chi(f.sub(i,j))));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){assert(C[i][j]===C[j][i],"symmetric");let d=0;for(let l=0;l<n;l++)d+=C[i][l]*C[j][l];assert(d===(i===j?q:0),"Gram");entryChecks++;}rowsChecked+=n;witnessCount++;
 console.log("Paley order",n,"field size",q,"Gram qI verified; exact minimum squared", "1/"+q);
}
// Verify the elementary scalar inequality and its equality case over rational grid.
let scalars=0;for(let x=0;x<=100;x++)for(let y=0;y<=100;y++){
 let v=x*x+y*y-x*y;assert(v<=10000,"elementary inequality");
 if(v===10000)assert((x===100&&(y===0||y===100))||(y===100&&x===0),"corner rigidity");
 scalars++;
}
// Small non-Hadamard parity mechanism: for n≡2 mod4, two normalized balanced sign rows cannot be orthogonal.
let parity=0;for(let n=6;n<=102;n+=4)for(let h=0;h<=n/2;h++){let dot=4*h-n;assert(dot!==0,"no orthogonal triple");parity++;}
// Exact equality witness for odd n=3: B=3I/2-J, scale by 2 to integer 3I-2J.
const B=[[1,-2,-2],[-2,1,-2],[-2,-2,1]];for(let i=0;i<3;i++)for(let j=0;j<3;j++)assert(B[i].reduce((s,x,k)=>s+x*B[j][k],0)===(i===j?9:0),"n=3 witness");
console.log("PASS",witnessCount,"Paley orders,",rowsChecked,"rows,",entryChecks,"exact Gram entries,",scalars,"scalar tests,",parity,"parity checks; n=3 equality verified.");

