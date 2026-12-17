import GapChainJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapChainJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapChainJC1 "article.tex" using GapChainJC1.Proofs
