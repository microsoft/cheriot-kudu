clear -all

# use sv2017 standard
# +define+FETCH_CORRECT_FORMAL 

analyze -sv17 +define+FORMAL ../rtl/dual_fifo.sv    

# SBD FIFO configuration, use Width 8 to reduce FV run time
elaborate -parameter Depth 8 -parameter PplRead 0 -parameter Width 8 -parameter WrThrough 0 -top dual_fifo
reset ~rst_ni
clock clk_i
prove -bg -all

