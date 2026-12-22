import GapNucleusJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNucleusJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNucleusJC1 "article.tex" using GapNucleusJC1.Proofs
