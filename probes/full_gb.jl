# Input: quadratic kernel from quadrics.py. Last homogeneous variable q0 is set to 1.
# Every p-minor follows recursively by Laplace (T: by diagonal deletion), so these
# quadrics generate the entire affine kernel. Graded reverse lex commutes with
# homogenization by its last variable. The resulting heads give the full projective GB.
using Nemo, Groebner

function run(path, output, characteristic)
    rows = readlines(path)
    labels = split(rows[1]); N = length(labels)
    field = iszero(characteristic) ? QQ : GF(characteristic)
    R, x = polynomial_ring(field, String.(labels[1:end-1]); internal_ordering=:degrevlex)
    push!(x,one(R))
    function polynomial(line)
        words=split(line)
        f=zero(R)
        for i in 1:3:length(words)
            frac=split(words[i],'/'); a=field(parse(BigInt,frac[1]))
            if length(frac)==2
                a /= field(parse(BigInt,frac[2]))
            end
            f+=a*x[parse(Int,words[i+1])]*x[parse(Int,words[i+2])]
        end
        f
    end
    polys=polynomial.(rows[2:end])
    println("$(basename(path)) characteristic=$characteristic quadrics=$(length(polys))"); flush(stdout)
    elapsed=@elapsed gb=Groebner.groebner(polys; certify=true, linalg=:deterministic, homogenize=:no)
    heads=[first(exponent_vectors(f)) for f in gb]
    hist=[(k,count(e->sum(e)==k,heads)) for k in sort(unique(sum.(heads)))]
    println("basis=$(length(gb)) degrees=$hist nonsquarefree=$(count(e->maximum(e)>1,heads)) seconds=$elapsed"); flush(stdout)
    open(output,"w") do io
        println(io,join(labels," "))
        for e in heads
            println(io,join([i for i in 1:N-1 for _ in 1:e[i]]," "))
        end
    end
    open(splitext(output)[1]*".basis","w") do io
        println(io,join(labels," "))
        for f in gb
            degree=total_degree(f)
            terms=String[]
            for (c,e) in zip(coefficients(f),exponent_vectors(f))
                word=[i for i in 1:N-1 for _ in 1:e[i]]
                append!(word,fill(N,degree-length(word)))
                push!(terms,replace(string(c),"//"=>"/")*" "*join(word,","))
            end
            println(io,join(terms,";"))
        end
    end
end
run(ARGS[1],ARGS[2],parse(Int,get(ARGS,3,"0")))
