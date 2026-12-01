using Nemo, Groebner

const NOTEBOOK_POSET_37 = [
    237, 367, 357, 267, 347, 567, 236, 137, 467, 257, 356, 167, 457,
    346, 256, 157, 136, 247, 456, 235, 147, 156, 246, 345, 127, 146,
    135, 245, 126, 145, 234, 134, 125, 124, 123,
]

function permutations(values)
    length(values) <= 1 && return [collect(values)]
    result = Vector{Vector{eltype(values)}}()
    for index in eachindex(values)
        remaining = [values[j] for j in eachindex(values) if j != index]
        for tail in permutations(remaining)
            push!(result, [values[index]; tail])
        end
    end
    result
end

function permutation_sign(values)
    inversions = sum(values[i] > values[j] for i in eachindex(values) for j in i+1:length(values))
    iseven(inversions) ? 1 : -1
end

function run_case(n, prime, toric)
    n == 7 || error("This regression script is for (3,7).")
    field = prime == 0 ? QQ : GF(prime)
    tuples = [lpad(string(value), 3, '0') for value in NOTEBOOK_POSET_37]
    labels = String[]
    for tuple in tuples
        push!(labels, "p$tuple")
        entries = parse.(Int, collect(tuple))
        count(>(3), entries) <= 1 && push!(labels, "q$tuple")
    end

    xnames = ["x$(i)$(j)" for i in 1:3 for j in 4:n]
    names = vcat(["s", "t"], xnames, labels)
    ring, variables = polynomial_ring(field, names; internal_ordering=:degrevlex)
    index = Dict(string(variable) => variable for variable in variables)
    aux = variables[1:2+3*(n-3)]
    chart = variables[length(aux)+1:end]
    ordering = Groebner.DegRevLex(aux...) * Groebner.DegRevLex(chart...)

    function image_of(label, monomial_model)
        entries = sort(parse.(Int, collect(label[2:end])))
        rows = findall(row -> !(row in entries), 1:3)
        cols = filter(>(3), entries)
        size = length(rows)
        variable(i, j) = index["x$(rows[i])$(cols[j])"]
        diagonal = prod((variable(i, i) for i in 1:size); init=one(ring))
        minor = diagonal
        if !monomial_model && size > 1
            minor = zero(ring)
            column_indices = collect(1:size)
            for permutation in permutations(column_indices)
                row_term = prod(variable(i, j) for (i, j) in enumerate(permutation))
                minor += permutation_sign(permutation) * row_term
            end
        end
        scalar = startswith(label, "p") ? index["t"] : index["s"]
        scalar * minor
    end

    input = [index[label] - image_of(label, toric) for label in labels]
    elapsed = @elapsed basis = Groebner.groebner(input; ordering)
    heads = Set{Tuple}()
    for polynomial in basis
        terms = collect(exponent_vectors(polynomial))
        any(exponent -> any(!iszero, exponent[1:length(aux)]), terms) && continue
        push!(heads, Tuple(first(terms)[length(aux)+1:end]))
    end
    degrees = sort(unique(sum(head) for head in heads))
    distribution = [degree => count(head -> sum(head) == degree, heads) for degree in degrees]
    squarefree = all(head -> maximum(head; init=0) <= 1, heads)
    println("n=$n characteristic=$prime toric=$toric seconds=$elapsed heads=$(length(heads)) by_degree=$distribution squarefree=$squarefree")
    heads
end

graph_heads = run_case(7, 0, false)
toric_heads = run_case(7, 0, true)
println("initial_ideals_equal=$(graph_heads == toric_heads)")
