import GapOrderedTupleGraphs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderedTupleGraphs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderedTupleGraphs "article.tex" using GapOrderedTupleGraphs.Proofs
