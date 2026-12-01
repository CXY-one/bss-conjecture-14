# Elimination for the graph and its diagonal-monomial model, BSS Example 13.
# julia probe_example13.jl [32003|0]
using Nemo, Groebner

function run_example(prime)
    labels = split("p623 q623 p563 p463 p526 p163 q163 p456 p523 q523 p156 p426 p453 p146 p153 q153 p425 p126 q126 p145 p423 q423 p125 q125 p143 q143 p124 q124 p123 q123")
    xnames = ["x$(i)$(j)" for i in 1:3 for j in 4:6]
    field = prime == 0 ? QQ : GF(prime)
    R, vars = polynomial_ring(field, vcat(["t", "s"], xnames, labels); internal_ordering=:degrevlex)
    index = Dict(string(v) => v for v in vars)
    aux = vars[1:11]
    chart = vars[12:end]
    order = Groebner.DegRevLex(aux...) * Groebner.DegRevLex(chart...)
    function value(label, toric)
        entries = [parse(Int, string(c)) for c in label[2:end]]
        rows = findall(>(3), entries)
        cols = entries[rows]
        k = length(rows)
        m(i, j) = index["x$(rows[i])$(cols[j])"]
        v = prod((m(i,i) for i in 1:k); init=one(R))
        if !toric && k == 2
            v -= m(1,2)*m(2,1)
        elseif !toric && k == 3
            v += m(1,2)*m(2,3)*m(3,1) + m(1,3)*m(2,1)*m(3,2)
            v -= m(1,3)*m(2,2)*m(3,1) + m(1,2)*m(2,1)*m(3,3) + m(1,1)*m(2,3)*m(3,2)
        end
        return (startswith(label,"p") ? index["t"] : index["s"]) * v
    end
    function getheads(toric)
        input = [index[a] - value(a, toric) for a in labels]
        time_elapsed = @elapsed basis = Groebner.groebner(input; ordering=order)
        heads = Set{Tuple}()
        for f in basis
            terms = collect(exponent_vectors(f))
            any(e -> any(!iszero, e[1:11]), terms) && continue
            # The original Nemo ring sorts terms by degrevlex globally, so its
            # first term in the eliminated subring uses precisely the chart order.
            push!(heads, Tuple(first(terms)[12:end]))
        end
        println("field=$field toric=$toric elapsed_seconds=$time_elapsed heads=$(length(heads)) by_degree=$([k=>count(e->sum(e)==k,heads) for k in sort(unique(sum.(collect(heads))))]) squarefree=$(all(e -> maximum(e) <= 1, heads))")
        return heads
    end
    actual = getheads(false)
    toric = getheads(true)
    println("initial_ideals_equal=$(actual == toric)")
    @assert actual == toric && length(actual) == 132
    @assert all(e -> maximum(e) <= 1, actual)
    @assert [count(e -> sum(e) == k, actual) for k in 2:4] == [106,21,5]
end
run_example(isempty(ARGS) ? 32003 : parse(Int, ARGS[1]))
