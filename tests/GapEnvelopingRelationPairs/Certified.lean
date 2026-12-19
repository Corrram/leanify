import GapEnvelopingRelationPairs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEnvelopingRelationPairs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEnvelopingRelationPairs "article.tex" using GapEnvelopingRelationPairs.Proofs
