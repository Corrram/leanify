import GapUnblockJA77.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA77.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA77 "article.tex" using GapUnblockJA77.Proofs
